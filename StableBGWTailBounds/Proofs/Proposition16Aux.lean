/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.WalkTransfer
import StableBGWTailBounds.Proofs.CodingTransfer
import BGW.StableTrees.LeafConditioning.Passage.Atoms

/-!
# Proof of Proposition 16

Finite forest codings are matched to stopped random walks by their code-word atoms. The critical
finite-tree weights provide normalization and almost-sure finiteness of the hitting times.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite
open scoped ENNReal BigOperators

namespace StableBGWTailBounds

private theorem bgwLaw_singleton (μ : PMF ℕ) (t : PlaneTree) :
    bgwLaw μ {t} = PlaneTree.weight (fun d => μ d) t := by
  classical
  rw [bgwLaw, Measure.sum_apply _ (MeasurableSet.singleton t)]
  calc
    ∑' s : PlaneTree, (PlaneTree.weight (fun d => μ d) s • Measure.dirac s) {t} =
        (PlaneTree.weight (fun d => μ d) t • Measure.dirac t) {t} := by
      apply tsum_eq_single t
      intro s hs
      rw [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton t)]
      simp [hs]
    _ = PlaneTree.weight (fun d => μ d) t := by
      rw [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton t)]
      simp

private theorem forestLaw_singleton (μ : PMF ℕ) [SigmaFinite (bgwLaw μ)] {j : ℕ}
    (F : Fin j → PlaneTree) :
    forestLaw μ j {F} = ∏ i, PlaneTree.weight (fun d => μ d) (F i) := by
  rw [forestLaw, Measure.pi_singleton]
  apply Finset.prod_congr rfl
  intro i hi
  exact bgwLaw_singleton μ (F i)

private noncomputable def bfsDecode (t : PlaneTree) : PlaneTree :=
  Classical.choose (PlaneTree.exists_ofBreadthFirstIncrements?_eq_some t.increments
    (PlaneTree.isTreeExcursion_increments t))

private theorem breadthFirstIncrements_bfsDecode (t : PlaneTree) :
    PlaneForest.breadthFirstIncrements [bfsDecode t] = t.increments := by
  exact PlaneTree.breadthFirstIncrements_of_ofBreadthFirstIncrements?_eq_some
    (Classical.choose_spec (PlaneTree.exists_ofBreadthFirstIncrements?_eq_some t.increments
      (PlaneTree.isTreeExcursion_increments t)))

private noncomputable def bfsEncode (t : PlaneTree) : PlaneTree :=
  Classical.choose (PlaneTree.exists_ofIncrements?_eq_some
    (PlaneForest.breadthFirstIncrements [t])
    (PlaneTree.isTreeExcursion_breadthFirstIncrements t))

private theorem increments_bfsEncode (t : PlaneTree) :
    (bfsEncode t).increments = PlaneForest.breadthFirstIncrements [t] := by
  exact PlaneTree.increments_ofIncrements? (Classical.choose_spec
    (PlaneTree.exists_ofIncrements?_eq_some (PlaneForest.breadthFirstIncrements [t])
      (PlaneTree.isTreeExcursion_breadthFirstIncrements t)))

private noncomputable def decodeTree (o : VertexOrder) (t : PlaneTree) : PlaneTree :=
  match o with
  | .lex => t
  | .rev => t.mirror
  | .bfs => bfsEncode t

private noncomputable def encodeTree (o : VertexOrder) (t : PlaneTree) : PlaneTree :=
  match o with
  | .lex => t
  | .rev => t.mirror
  | .bfs => bfsDecode t

private theorem codingJumps_decodeTree (o : VertexOrder) (t : PlaneTree) :
    codingJumps o t = (decodeTree o t).increments := by
  cases o with
  | lex => exact codingJumps_lex t
  | rev => exact codingJumps_rev t
  | bfs => exact (codingJumps_bfs t).trans (increments_bfsEncode t).symm

private theorem decodeTree_weight (p : ℕ → ℝ≥0∞) (o : VertexOrder) (t : PlaneTree) :
    PlaneTree.weight p (decodeTree o t) = PlaneTree.weight p t := by
  cases o with
  | lex => rfl
  | rev => exact PlaneTree.weight_mirror p t
  | bfs =>
    calc
      PlaneTree.weight p (bfsEncode t) =
          BGW.walkWeight p (bfsEncode t).increments :=
        (PlaneTree.walkWeight_increments p _).symm
      _ = BGW.walkWeight p (PlaneForest.breadthFirstIncrements [t]) := by
        rw [← increments_bfsEncode t]
      _ = PlaneTree.weight p t := PlaneTree.walkWeight_breadthFirstIncrements p t

private theorem bfsEncode_bfsDecode (t : PlaneTree) : bfsEncode (bfsDecode t) = t := by
  apply PlaneTree.increments_injective
  rw [increments_bfsEncode, breadthFirstIncrements_bfsDecode]

private theorem decode_encodeTree (o : VertexOrder) (t : PlaneTree) :
    decodeTree o (encodeTree o t) = t := by
  cases o with
  | lex => rfl
  | rev => exact PlaneTree.mirror_mirror t
  | bfs => exact bfsEncode_bfsDecode t

private theorem decodeTree_injective (o : VertexOrder) :
    Function.Injective (decodeTree o) := by
  intro t s h
  have hc : codingJumps o t = codingJumps o s := by
    rw [codingJumps_decodeTree, codingJumps_decodeTree, h]
  cases o with
  | lex =>
    rw [codingJumps_lex, codingJumps_lex] at hc
    exact PlaneTree.increments_injective hc
  | rev =>
    rw [codingJumps_rev, codingJumps_rev] at hc
    have ht : t.mirror = s.mirror := PlaneTree.increments_injective hc
    rw [← PlaneTree.mirror_mirror t, ← PlaneTree.mirror_mirror s, ht]
  | bfs =>
    rw [codingJumps_bfs, codingJumps_bfs] at hc
    exact PlaneTree.breadthFirstIncrements_injective hc

private noncomputable def forestWord (o : VertexOrder) {j : ℕ} (F : Fin j → PlaneTree) : List ℤ :=
  ((List.ofFn fun i => codingJumps o (F i)).flatten)

private noncomputable def decodedForest (o : VertexOrder) {j : ℕ} (F : Fin j → PlaneTree) :
    PlaneForest :=
  List.ofFn fun i => decodeTree o (F i)

private theorem forestWord_eq_increments_decoded (o : VertexOrder) {j : ℕ}
    (F : Fin j → PlaneTree) :
    forestWord o F = PlaneForest.increments (decodedForest o F) := by
  simp only [forestWord, decodedForest, PlaneForest.increments, List.map_ofFn,
    Function.comp_def, codingJumps_decodeTree]

private theorem forestWord_injective (o : VertexOrder) {j : ℕ} :
    Function.Injective (forestWord o (j := j)) := by
  intro F G h
  have hinc : PlaneForest.increments (decodedForest o F) =
      PlaneForest.increments (decodedForest o G) := by
    rw [← forestWord_eq_increments_decoded, ← forestWord_eq_increments_decoded, h]
  have hlist : decodedForest o F = decodedForest o G := PlaneForest.increments_injective hinc
  have hfun : (fun i => decodeTree o (F i)) = (fun i => decodeTree o (G i)) :=
    List.ofFn_inj.mp hlist
  funext i
  exact decodeTree_injective o (congrFun hfun i)

private theorem forestWord_surjective (o : VertexOrder) {j : ℕ} (hj : 1 ≤ j) (x : List ℤ)
    (hx : IsForestCode j x) :
    ∃ F : Fin j → PlaneTree, forestWord o F = x := by
  obtain ⟨ts, ⟨hlen, hinc⟩, huniq⟩ :=
    (PlaneForest.isForestCode_iff_existsUnique hj x).mp hx
  let us : PlaneForest := ts.map (encodeTree o)
  have huslen : us.length = j := by simp [us, hlen]
  let F : Fin j → PlaneTree := fun i => us.get ⟨i, by simp [huslen]⟩
  have hF : List.ofFn F = us := by
    apply List.ext_getElem (by simp [huslen])
    intro q hq hq'
    simp [F]
  refine ⟨F, ?_⟩
  have hdec : decodedForest o F = ts := by
    change List.ofFn (fun i => decodeTree o (F i)) = ts
    rw [show (fun i => decodeTree o (F i)) = decodeTree o ∘ F by rfl,
      ← List.map_ofFn, hF]
    simp only [us, List.map_map, Function.comp_def]
    have he : (fun t => decodeTree o (encodeTree o t)) = id := by
      funext t
      exact decode_encodeTree o t
    rw [he, List.map_id]
  rw [forestWord_eq_increments_decoded, hdec, hinc]

private theorem isForestCode_forestWord (o : VertexOrder) {j : ℕ} (hj : 1 ≤ j)
    (F : Fin j → PlaneTree) : IsForestCode j (forestWord o F) := by
  apply (PlaneForest.isForestCode_iff_existsUnique hj _).mpr
  refine ⟨decodedForest o F, ⟨by simp [decodedForest], (forestWord_eq_increments_decoded o F).symm⟩, ?_⟩
  intro ts hts
  apply PlaneForest.increments_injective
  exact hts.2.trans (forestWord_eq_increments_decoded o F)

private theorem forestWord_atom (μ : PMF ℕ) [SigmaFinite (bgwLaw μ)] {o : VertexOrder}
    {j : ℕ} (hj : 1 ≤ j) (x : List ℤ) :
    ((forestLaw μ j).map (forestWord o)) {x} =
      Set.indicator {x | IsForestCode j x} (BGW.walkWeight (fun d => μ d)) x := by
  classical
  by_cases hx : IsForestCode j x
  · obtain ⟨F, hF⟩ := forestWord_surjective o hj x hx
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton x)]
    have hpre : (forestWord (j := j) o) ⁻¹' {x} = {F} := by
      ext G
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hG
        exact forestWord_injective o (hG.trans hF.symm)
      · intro hG
        subst G
        exact hF
    rw [hpre, forestLaw_singleton, Set.indicator_of_mem (s := {y | IsForestCode j y}) hx]
    calc
      (∏ i, PlaneTree.weight (fun d => μ d) (F i)) =
          ∏ i, PlaneTree.weight (fun d => μ d) (decodeTree o (F i)) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact (decodeTree_weight _ o (F i)).symm
      _ = ((decodedForest o F).map (PlaneTree.weight (fun d => μ d))).prod := by
        rw [decodedForest, List.map_ofFn, List.prod_ofFn]
        rfl
      _ = BGW.walkWeight (fun d => μ d) (PlaneForest.increments (decodedForest o F)) :=
        (PlaneForest.walkWeight_increments _ _).symm
      _ = BGW.walkWeight (fun d => μ d) x := by
        rw [← forestWord_eq_increments_decoded, hF]
  · rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton x)]
    have hpre : (forestWord (j := j) o) ⁻¹' {x} = ∅ := by
      ext G
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hG
      exact hx (hG ▸ isForestCode_forestWord o hj G)
    rw [hpre, measure_empty, Set.indicator_of_notMem (s := {y | IsForestCode j y}) hx]

private theorem isFirstHit_iff_hittingTime_eq {j n : ℕ} (ω : ℕ → ℕ) :
    LeafConditioning.IsFirstHit j ω n ↔ hittingTime j ω = n := by
  rw [hittingTime_eq_forestCode_iff]
  unfold LeafConditioning.IsFirstHit IsForestCode
  have hfull : walk ω n = (List.ofFn (steps n ω)).sum := by
    have h := walk_eq_sum_take ω (le_refl n)
    rw [List.take_of_length_le (by simp)] at h
    exact h
  constructor
  · rintro ⟨hend, hbefore⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      simp only [steps, step]
      omega
    · simp only [List.sum_ofFn, steps, step]
      exact (Fin.sum_univ_eq_sum_range (f := fun k : ℕ => (ω k : ℤ) - 1) n).trans hend
    · intro i hi
      simp only [List.length_ofFn] at hi
      rw [← walk_eq_sum_take (n := n) ω (Nat.le_of_lt hi)]
      exact hbefore i hi
  · rintro ⟨hge, hend, hbefore⟩
    refine ⟨?_, ?_⟩
    · change walk ω n = -(j : ℤ)
      rw [hfull]
      exact hend
    · intro i hi
      change -((j : ℤ)) < walk ω i
      rw [walk_eq_sum_take ω (Nat.le_of_lt hi)]
      exact hbefore i (by simpa using hi)

private noncomputable def stepsWord (j : ℕ) (ω : ℕ → ℕ) : List ℤ :=
  List.ofFn (steps (hittingTime j ω).toNat ω)

private theorem hittingTime_mass_eq_forestWeight (μ : PMF ℕ) {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    stepsLaw μ {ω | hittingTime j ω = n} = forestWeight (fun d => μ d) j n := by
  rw [stepsLaw_hittingTime_mass, pi_eq_tsum_indicator]
  have hrange : Function.support (Set.indicator
      {x : List ℤ | IsForestCode j x ∧ x.length = n}
      (BGW.walkWeight (fun d => μ d))) ⊆ Set.range (stepWord (n := n)) := by
    intro x hx
    by_contra h
    apply hx
    have hx' : x ∉ {x : List ℤ | IsForestCode j x ∧ x.length = n} := by
      intro hx'
      apply h
      exact exists_stepWord_eq_of_entries hx'.2 hx'.1.1
    exact Set.indicator_of_notMem hx' _
  rw [forestWeight_eq_tsum_codes _ hj, ← stepWord_injective.tsum_eq hrange]
  simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  apply tsum_congr
  intro ω
  by_cases hx : IsForestCode j (stepWord ω)
  · have hc : ω ∈ countForestCodes j n := (mem_countForestCodes ω).mpr hx
    have hxlen : (stepWord ω).length = n := by simp [stepWord]
    have hxc : stepWord ω ∈ {y : List ℤ | IsForestCode j y ∧ y.length = n} :=
      ⟨hx, hxlen⟩
    rw [Set.indicator_of_mem hc, Set.indicator_of_mem hxc, walkWeight_stepWord]
  · have hc : ω ∉ countForestCodes j n := by
      rw [mem_countForestCodes ω]
      exact hx
    have hxc : stepWord ω ∉ {y : List ℤ | IsForestCode j y ∧ y.length = n} := by
      rintro ⟨hcode, hlen⟩
      exact hx hcode
    rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hxc]

private def codeLength (j n : ℕ) : Set (List ℤ) := {x | IsForestCode j x ∧ x.length = n}

private theorem forestWord_codeLength_atom (μ : PMF ℕ) [SigmaFinite (bgwLaw μ)]
    {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    ((forestLaw μ j).map (forestWord .lex)) (codeLength j n) =
      forestWeight (fun d => μ d) j n := by
  unfold codeLength
  rw [forestWeight_eq_tsum_codes _ hj, ← Measure.tsum_indicator_apply_singleton
    ((forestLaw μ j).map (forestWord .lex)) {x : List ℤ | IsForestCode j x ∧ x.length = n}
    (Set.to_countable _).measurableSet]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ {y : List ℤ | IsForestCode j y ∧ y.length = n}
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, forestWord_atom μ hj x,
      Set.indicator_of_mem (s := {y | IsForestCode j y}) hx.1]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

private theorem tsum_forestWeight (μ : PMF ℕ) [IsProbabilityMeasure (bgwLaw μ)]
    {j : ℕ} (hj : 1 ≤ j) :
    ∑' n : ℕ, forestWeight (fun d => μ d) j n = 1 := by
  let _ : IsProbabilityMeasure (forestLaw μ j) := by
    rw [forestLaw]
    infer_instance
  have hdisj : Pairwise (Function.onFun Disjoint (codeLength j)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro x hx hxm
    have hn : x.length = n := hx.2
    have hm' : x.length = m := hxm.2
    exact hnm (by omega)
  have hm : ∀ n, MeasurableSet (codeLength j n) := fun _ => (Set.to_countable _).measurableSet
  unfold codeLength at hm
  have hsets : {x | IsForestCode j x} = ⋃ n : ℕ, codeLength j n := by
    ext x
    simp only [codeLength, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨x.length, hx, rfl⟩
    · rintro ⟨n, hx, hlen⟩
      exact hx
  calc
    ∑' n : ℕ, forestWeight (fun d => μ d) j n =
        ∑' n : ℕ, ((forestLaw μ j).map (forestWord .lex)) (codeLength j n) := by
      exact tsum_congr fun n => (forestWord_codeLength_atom μ hj n).symm
    _ = ((forestLaw μ j).map (forestWord .lex)) (⋃ n, codeLength j n) := by
      rw [measure_iUnion hdisj hm]
    _ = ((forestLaw μ j).map (forestWord .lex)) {x | IsForestCode j x} := by
      rw [hsets]
    _ = 1 := by
      rw [Measure.map_apply (measurable_of_countable _)
        (Set.to_countable _).measurableSet]
      have huniv : (forestWord .lex (j := j)) ⁻¹' {x | IsForestCode j x} = Set.univ := by
        ext F
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact isForestCode_forestWord .lex hj F
      rw [huniv, measure_univ]

/-- For a probability forest law, the hitting time is almost surely finite. -/
theorem proposition16_ae_hittingTime_ne_top (μ : PMF ℕ) [IsProbabilityMeasure (bgwLaw μ)]
    {j : ℕ} (hj : 1 ≤ j) :
    ∀ᵐ ω ∂stepsLaw μ, hittingTime j ω ≠ ⊤ := by
  let _ : IsProbabilityMeasure (stepsLaw μ) := by
    rw [stepsLaw]
    infer_instance
  have hm : MeasurableSet {ω : ℕ → ℕ | hittingTime j ω ≠ ⊤} :=
    (measurable_hittingTime j) (MeasurableSet.compl (MeasurableSet.singleton ⊤))
  have hsets : {ω : ℕ → ℕ | hittingTime j ω ≠ ⊤} =
      ⋃ n : ℕ, {ω | hittingTime j ω = (n : ℕ∞)} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ENat.ne_top_iff_exists.trans (exists_congr fun n => eq_comm)
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun n : ℕ => {ω | hittingTime j ω = (n : ℕ∞)})) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro ω hn hm'
    apply hnm
    have hc : (n : ℕ∞) = (m : ℕ∞) := hn.symm.trans hm'
    exact_mod_cast hc
  have hmeas : ∀ n : ℕ, MeasurableSet {ω : ℕ → ℕ | hittingTime j ω = (n : ℕ∞)} :=
    fun n => by
      change MeasurableSet ((hittingTime j) ⁻¹' {(n : ℕ∞)})
      exact (measurable_hittingTime j) (MeasurableSet.singleton n)
  have htotal : stepsLaw μ {ω : ℕ → ℕ | hittingTime j ω ≠ ⊤} = 1 := by
    calc
      stepsLaw μ {ω : ℕ → ℕ | hittingTime j ω ≠ ⊤} =
          ∑' n : ℕ, stepsLaw μ {ω | hittingTime j ω = (n : ℕ∞)} := by
        rw [hsets, measure_iUnion hdisj hmeas]
      _ = ∑' n : ℕ, forestWeight (fun d => μ d) j n := by
        exact tsum_congr fun n => hittingTime_mass_eq_forestWeight μ hj n
      _ = 1 := tsum_forestWeight μ hj
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff hm).mpr htotal

/-- The finite-tree law is a probability measure for a critical offspring distribution
whose point mass at one is not one. -/
theorem proposition16_isProbabilityMeasure_bgwLaw_ofCritical (μ : PMF ℕ)
    (hc : IsCritical μ) (h1 : μ 1 ≠ 1) : IsProbabilityMeasure (bgwLaw μ) := by
  have hn1 : μ.toMeasure {1} ≠ 1 := by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton 1)]
    exact h1
  have hmean : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one μ).mp hc
  have htot := tsum_weight_eq_one μ.toMeasure hmean.le hn1
  simp_rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)] at htot
  constructor
  rw [bgwLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
  simpa only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one] using htot

private theorem stepsWord_eq_stoppedWordEvent_of_code {j : ℕ} (hj : 1 ≤ j)
    {x : List ℤ} (hx : IsForestCode j x) (ω : ℕ → ℕ) :
    stepsWord j ω = x ↔ ω ∈ LeafConditioning.stoppedWordEvent j x := by
  constructor
  · intro hw
    have hlen : (hittingTime j ω).toNat = x.length := by
      have h := congrArg List.length hw
      simpa only [stepsWord, List.length_ofFn] using h
    have hne : hittingTime j ω ≠ ⊤ := by
      intro htop
      have hzero : x.length = 0 := by simpa [htop] using hlen.symm
      have hx0 : x = [] := List.length_eq_zero_iff.mp hzero
      have hs := hx.2.1
      simp [hx0] at hs
      omega
    have hhit : hittingTime j ω = x.length := by
      have hcoe := ENat.natCast_toNat hne
      rw [hlen] at hcoe
      exact hcoe.symm
    refine ⟨(isFirstHit_iff_hittingTime_eq ω).mpr hhit, ?_⟩
    intro i hi
    have hlist : List.ofFn (steps x.length ω) = x := by
      change List.ofFn (steps (hittingTime j ω).toNat ω) = x at hw
      rw [hhit] at hw
      exact hw
    have hs := congrArg (fun l : List ℤ => l[i]?) hlist
    simp only [List.getElem?_ofFn, hi, List.getElem?_eq_getElem hi] at hs
    exact Option.some.inj hs
  · rintro ⟨hhit, hsteps⟩
    have hn : hittingTime j ω = x.length :=
      (isFirstHit_iff_hittingTime_eq ω).mp hhit
    change List.ofFn (steps (hittingTime j ω).toNat ω) = x
    rw [hn, ENat.toNat_natCast]
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp only [List.getElem_ofFn]
    exact hsteps i hi'

private theorem measurable_stepsWord (j : ℕ) : Measurable (stepsWord j) := by
  intro s hs
  have hset : (stepsWord j) ⁻¹' s = ⋃ n : ℕ∞,
      {ω | hittingTime j ω = n ∧ List.ofFn (steps n.toNat ω) ∈ s} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hw
      exact ⟨hittingTime j ω, rfl, hw⟩
    · rintro ⟨n, hn, hw⟩
      change List.ofFn (steps (hittingTime j ω).toNat ω) ∈ s
      rw [hn]
      exact hw
  rw [hset]
  apply MeasurableSet.iUnion
  intro n
  change MeasurableSet ((hittingTime j) ⁻¹' {n} ∩
    ((fun ω : ℕ → ℕ => List.ofFn (steps n.toNat ω)) ⁻¹' s))
  refine ((measurable_hittingTime j) ?_).inter ?_
  · exact MeasurableSet.singleton n
  · exact ((measurable_of_countable (fun v : Fin n.toNat → ℤ => List.ofFn v)).comp
      (measurable_steps n.toNat)) hs

private theorem stepsWord_atom (μ : PMF ℕ) {j : ℕ} (hj : 1 ≤ j)
    (hfin : ∀ᵐ ω ∂stepsLaw μ, hittingTime j ω ≠ ⊤) (x : List ℤ) :
    ((stepsLaw μ).map (stepsWord j)) {x} =
      Set.indicator {x | IsForestCode j x} (BGW.walkWeight (fun d => μ d)) x := by
  classical
  by_cases hx : IsForestCode j x
  · rw [Measure.map_apply (measurable_stepsWord j) (MeasurableSet.singleton x)]
    have hpre : (stepsWord j) ⁻¹' {x} = LeafConditioning.stoppedWordEvent j x := by
      ext ω
      exact stepsWord_eq_stoppedWordEvent_of_code hj hx ω
    rw [hpre, stepsLaw, LeafConditioning.Passage.Atoms.stoppedWordEvent_measure_eq_walkWeight,
      Set.indicator_of_mem (s := {y | IsForestCode j y}) hx]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    rw [Set.indicator_of_mem (s := {y | IsForestCode j y})
      (f := BGW.walkWeight (fun d => μ d)) hx]
  · have htop : stepsLaw μ {ω | hittingTime j ω = ⊤} = 0 := by
      simpa only [not_not] using ae_iff.mp hfin
    rw [Measure.map_apply (measurable_stepsWord j) (MeasurableSet.singleton x)]
    have hpre : (stepsWord j) ⁻¹' {x} ⊆ {ω | hittingTime j ω = ⊤} := by
      intro ω hw
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
      change hittingTime j ω = ⊤
      by_contra hne
      apply hx
      have hlen : (hittingTime j ω).toNat = x.length := by
        have h := congrArg List.length hw
        simpa only [stepsWord, List.length_ofFn] using h
      have hhit : hittingTime j ω = x.length := by
        have hcoe := ENat.natCast_toNat hne
        rw [hlen] at hcoe
        exact hcoe.symm
      have hcode := (hittingTime_eq_forestCode_iff ω).mp hhit
      have hlist : List.ofFn (steps x.length ω) = x := by
        change List.ofFn (steps (hittingTime j ω).toNat ω) = x at hw
        rw [hhit] at hw
        exact hw
      simpa only [hlist] using hcode
    rw [measure_mono_null hpre htop, Set.indicator_of_notMem (s := {y | IsForestCode j y}) hx]

private theorem forestWordLaw (μ : PMF ℕ) [SigmaFinite (bgwLaw μ)] (o : VertexOrder)
    {j : ℕ} (hj : 1 ≤ j) (hfin : ∀ᵐ ω ∂stepsLaw μ, hittingTime j ω ≠ ⊤) :
    (forestLaw μ j).map (forestWord o) = (stepsLaw μ).map (stepsWord j) := by
  apply Measure.ext_of_singleton
  intro x
  rw [forestWord_atom μ hj x, stepsWord_atom μ hj hfin x]

private theorem forestWord_length (o : VertexOrder) {j : ℕ} (F : Fin j → PlaneTree) :
    (forestWord o F).length = forestSize F := by
  cases o with
  | lex =>
    simp [forestWord, forestSize, List.length_flatten, List.map_ofFn, Function.comp_def,
      codingJumps_lex, List.sum_ofFn]
  | rev =>
    simp [forestWord, forestSize, List.length_flatten, List.map_ofFn, Function.comp_def,
      codingJumps_rev, PlaneTree.size_mirror, List.sum_ofFn]
  | bfs =>
    simp only [forestWord, forestSize, List.length_flatten, List.map_ofFn, Function.comp_def,
      codingJumps_bfs, PlaneTree.length_breadthFirstIncrements_singleton]
    rw [List.sum_ofFn]

private theorem stoppedPath_eq_scanl_stepsWord (j : ℕ) (ω : ℕ → ℕ) :
    stoppedPath j ω = List.scanl (· + ·) 0 (stepsWord j ω) := by
  apply List.ext_getElem (by simp [stoppedPath, stepsWord, List.length_scanl])
  intro i hi hi'
  simp only [stoppedPath, List.getElem_map, List.getElem_range, List.getElem_scanl, stepsWord]
  change walk ω i = (List.foldl (· + ·) 0 (List.take i (List.ofFn
    (steps (hittingTime j ω).toNat ω))))
  rw [← List.sum_eq_foldl]
  exact walk_eq_sum_take ω (by
    have hlen : (stoppedPath j ω).length = (hittingTime j ω).toNat + 1 := by
      simp [stoppedPath]
    omega)

private theorem forestCoding_eq_scanl_forestWord (o : VertexOrder)
    {j : ℕ} (F : Fin j → PlaneTree) :
    forestCodingPath o F = List.scanl (· + ·) 0 (forestWord o F) := rfl

/-- Each forest coding path has the law of the stopped random walk. -/
theorem proposition16_forestPathLaw (μ : PMF ℕ) [SigmaFinite (bgwLaw μ)] (o : VertexOrder)
    {j : ℕ} (hj : 1 ≤ j) (hfin : ∀ᵐ ω ∂stepsLaw μ, hittingTime j ω ≠ ⊤) :
    (forestLaw μ j).map (forestCodingPath o) = (stepsLaw μ).map (stoppedPath j) := by
  have hw := forestWordLaw μ o hj hfin
  have hscan := congrArg (fun ν : Measure (List ℤ) => ν.map (List.scanl (· + ·) 0)) hw
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_stepsWord j)] at hscan
  rw [funext (forestCoding_eq_scanl_forestWord o),
    funext (stoppedPath_eq_scanl_stepsWord j)]
  exact hscan

/-- Total forest progeny has the law of the hitting time. -/
theorem proposition16_forestSizeLaw (μ : PMF ℕ) [SigmaFinite (bgwLaw μ)] {j : ℕ}
    (hj : 1 ≤ j) (hfin : ∀ᵐ ω ∂stepsLaw μ, hittingTime j ω ≠ ⊤) :
    (forestLaw μ j).map (fun F => (forestSize F : ℕ∞)) = (stepsLaw μ).map (hittingTime j) := by
  have hp := proposition16_forestPathLaw μ .lex hj hfin
  have hl := congrArg (fun ν : Measure (List ℤ) => ν.map (fun x => (x.length : ℕ∞))) hp
  have hmstop : Measurable (stoppedPath j) := by
    rw [funext (stoppedPath_eq_scanl_stepsWord j)]
    exact (measurable_of_countable (fun x : List ℤ => List.scanl (· + ·) 0 x)).comp
      (measurable_stepsWord j)
  rw [Measure.map_map (measurable_of_countable (fun x : List ℤ => (x.length : ℕ∞)))
      (measurable_of_countable _),
    Measure.map_map (measurable_of_countable (fun x : List ℤ => (x.length : ℕ∞))) hmstop] at hl
  have hlen := congrArg (fun ν : Measure ℕ∞ => ν.map (fun n : ℕ∞ => n - 1)) hl
  rw [Measure.map_map (measurable_of_countable (fun n : ℕ∞ => n - 1))
      (measurable_of_countable _),
    Measure.map_map (measurable_of_countable (fun n : ℕ∞ => n - 1)) ((measurable_of_countable (fun x : List ℤ => (x.length : ℕ∞))).comp hmstop)] at hlen
  calc
    (forestLaw μ j).map (fun F => (forestSize F : ℕ∞)) =
        (forestLaw μ j).map
          (fun F => ((forestCodingPath .lex F).length : ℕ∞) - 1) := by
      apply Measure.map_congr
      apply Filter.Eventually.of_forall
      intro F
      change (forestSize F : ℕ∞) = ((forestCodingPath .lex F).length : ℕ∞) - 1
      rw [forestCoding_eq_scanl_forestWord, List.length_scanl, forestWord_length,
        ENat.natCast_add]
      simp
    _ = (stepsLaw μ).map (fun ω => ((stoppedPath j ω).length : ℕ∞) - 1) := hlen
    _ = (stepsLaw μ).map (hittingTime j) := by
      apply Measure.map_congr
      filter_upwards [hfin] with ω hω
      have hlen_stop : (stoppedPath j ω).length = (hittingTime j ω).toNat + 1 := by
        simp [stoppedPath]
      rw [hlen_stop, ENat.natCast_add]
      change ((hittingTime j ω).toNat : ℕ∞) + 1 - 1 = hittingTime j ω
      rw [ENat.natCast_toNat hω]
      simp

end StableBGWTailBounds
