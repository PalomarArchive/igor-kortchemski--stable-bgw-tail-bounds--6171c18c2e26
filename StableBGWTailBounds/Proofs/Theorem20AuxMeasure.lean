/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Proofs.Theorem20AuxShape
import StableBGWTailBounds.Proofs.Theorem4
import StableBGWTailBounds.Proofs.ForestTransfer
import BGW.Spine.RootModifiedSize
import BGW.LocallyFinite.BridgeStatistics
import BGW.LocallyFinite.ForestDegreeBounds

/-!
# Root-to-forest transfer for Theorem 20

Exact finite-weight factorizations and normalizer comparisons for a root-modified tree
conditioned on its size.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function BGW BGW.StableTrees BGW.LocallyFinite
open BGW.Combinatorics.NonCrossingTree BGW.Probability.WordStatistics
open scoped ENNReal BigOperators

namespace StableBGWTailBounds.Theorem20

attribute [local instance] noncrossingMeasurableSpace noncrossingDiscreteMeasurableSpace

private noncomputable def rootWeight (t : PlaneTree) : ℝ≥0∞ :=
  uniformTreeRootOffspring.toMeasure {t.rootDegree} *
    (t.children.map (PlaneTree.weight (fun d => uniformTreeOrdinaryOffspring.toMeasure {d}))).prod

private theorem measure_eq_tsum_of_atoms (ν : Measure Tree) (w : PlaneTree → ℝ≥0∞)
    (hatom : ∀ t : PlaneTree, ν {t.toLocallyFinite} = w t) (A : Set Tree)
    (hsub : A ⊆ {T | FiniteVertices T}) :
    ν A = ∑' t : PlaneTree, Set.indicator {t | t.toLocallyFinite ∈ A} w t := by
  let S : Set PlaneTree := {t | t.toLocallyFinite ∈ A}
  have hset : A = ⋃ t : S, {t.1.toLocallyFinite} := by
    ext T
    constructor
    · intro hT
      obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr (hsub hT)
      exact Set.mem_iUnion.mpr ⟨⟨t, hT⟩, rfl⟩
    · intro hT
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hT
      rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact t.2
  conv_lhs => rw [hset]
  rw [measure_iUnion]
  · rw [tsum_subtype S (fun t => ν {t.toLocallyFinite})]
    apply tsum_congr
    intro t
    by_cases ht : t.toLocallyFinite ∈ A
    · rw [Set.indicator_of_mem (show t ∈ S from ht),
        Set.indicator_of_mem (show t ∈ {t | t.toLocallyFinite ∈ A} from ht), hatom]
    · rw [Set.indicator_of_notMem (show t ∉ S from ht), Set.indicator_of_notMem
      (show t ∉ {t | t.toLocallyFinite ∈ A} from ht)]
  · intro s t hst
    exact Set.disjoint_singleton.mpr fun heq =>
      hst (Subtype.ext (PlaneTree.toLocallyFinite_injective heq))
  · intro t
    exact measurableSet_singleton _

private theorem rootLaw_eq_tsum (A : Set Tree) (hsub : A ⊆ {T | FiniteVertices T}) :
    rootModifiedLaw uniformTreeRootOffspring.toMeasure uniformTreeOrdinaryOffspring.toMeasure A =
      ∑' t : PlaneTree, Set.indicator {t | t.toLocallyFinite ∈ A} rootWeight t := by
  apply measure_eq_tsum_of_atoms
  · intro t
    exact rootModifiedLaw_toLocallyFinite uniformTreeRootOffspring.toMeasure
      uniformTreeOrdinaryOffspring.toMeasure t
  · exact hsub

private theorem ordinaryLaw_eq_tsum (A : Set Tree) (hsub : A ⊆ {T | FiniteVertices T}) :
    bienaymeLaw uniformTreeOrdinaryOffspring.toMeasure A =
      ∑' t : PlaneTree, Set.indicator {t | t.toLocallyFinite ∈ A}
        (fun t => PlaneTree.weight (fun d => uniformTreeOrdinaryOffspring.toMeasure {d}) t) t := by
  apply measure_eq_tsum_of_atoms
  · intro t
    exact bienaymeLaw_toLocallyFinite uniformTreeOrdinaryOffspring.toMeasure t
  · exact hsub

private theorem rootLaw_subset_le (n : ℕ) (A : Set Tree) :
    rootModifiedLaw uniformTreeRootOffspring.toMeasure uniformTreeOrdinaryOffspring.toMeasure
        (sizeEvent n ∩ A) ≤
      5 * bienaymeLaw uniformTreeOrdinaryOffspring.toMeasure (sizeEvent n ∩ A) := by
  rw [rootLaw_eq_tsum _ (fun _ hT => hT.1.1), ordinaryLaw_eq_tsum _ (fun _ hT => hT.1.1),
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro t
  by_cases ht : t.toLocallyFinite ∈ sizeEvent n ∩ A
  · simp only [Set.indicator_of_mem (show t ∈ {t | t.toLocallyFinite ∈ sizeEvent n ∩ A} from ht),
      rootWeight]
    cases t with
    | node ts =>
      simp only [PlaneTree.rootDegree_node, PlaneTree.children_node, PlaneTree.weight_node]
      simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simpa only [mul_assoc, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        using mul_le_mul_left (root_atom_le ts.length)
        (ts.map (PlaneTree.weight (fun d => uniformTreeOrdinaryOffspring.toMeasure {d}))).prod
  · simp [Set.indicator, ht]

/-- Finite-tree maximum-outdegree event on the locally finite carrier. -/
def shapeMaxDegreeEvent (A : Set ℕ) : Set Tree :=
  PlaneTree.toLocallyFinite '' {t | t.maxDegree ∈ A}

/-- Definition of a maximum-outdegree event on the locally finite carrier. -/
theorem shapeMaxDegreeEvent_eq (A : Set ℕ) :
    shapeMaxDegreeEvent A = PlaneTree.toLocallyFinite '' {t | t.maxDegree ∈ A} := by
  rfl

/-- Membership of an embedded finite tree in a maximum-outdegree event. -/
theorem mem_shapeMaxDegreeEvent (A : Set ℕ) (t : PlaneTree) :
    t.toLocallyFinite ∈ shapeMaxDegreeEvent A ↔ t.maxDegree ∈ A := by
  constructor
  · rintro ⟨s, hs, heq⟩
    have hst : s = t := PlaneTree.toLocallyFinite_injective heq
    simpa [hst] using hs
  · intro ht
    exact ⟨t, ht, rfl⟩

private theorem maxDegree_node (ts : PlaneForest) :
    (PlaneTree.node ts).maxDegree = max ts.length (BGW.LocallyFinite.forestMaxDegree ts) := by
  simp [PlaneTree.maxDegree, BGW.LocallyFinite.forestMaxDegree, listMaxDegree,
    PlaneTree.degrees_node, PlaneForest.degrees, Finset.sup_insert]

private theorem rootLaw_size_degree_max (q j : ℕ) (A : Set ℕ) :
    rootModifiedLaw uniformTreeRootOffspring.toMeasure uniformTreeOrdinaryOffspring.toMeasure
        (sizeEvent (q + 1) ∩ {T | degree T = j} ∩ shapeMaxDegreeEvent A) =
      uniformTreeRootOffspring.toMeasure {j} * BGW.LocallyFinite.forestMaxDegreeWeight
        (fun d => uniformTreeOrdinaryOffspring.toMeasure {d}) j q {d | max j d ∈ A} := by
  rw [rootLaw_eq_tsum _ (fun _ hT => hT.1.1.1), ← PlaneTree.equivChildren.symm.tsum_eq,
    shapeMaxDegreeEvent, BGW.LocallyFinite.forestMaxDegreeWeight, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro ts
  have hmem : (PlaneTree.node ts).toLocallyFinite ∈
      sizeEvent (q + 1) ∩ {T | degree T = j} ∩
        (PlaneTree.toLocallyFinite '' {t | t.maxDegree ∈ A}) ↔
      ts.length = j ∧ PlaneForest.size ts = q ∧ BGW.LocallyFinite.forestMaxDegree ts ∈ {d | max j d ∈ A} := by
    rw [Set.mem_inter_iff, Set.mem_inter_iff, toLocallyFinite_mem_sizeEvent_iff]
    simp only [Set.mem_ofPred_eq, PlaneTree.degree_toLocallyFinite,
      PlaneTree.rootDegree_node, PlaneTree.size_node]
    constructor
    · rintro ⟨⟨hs, hj⟩, t, ht, heq⟩
      change t.maxDegree ∈ A at ht
      have ht' : t = PlaneTree.node ts := PlaneTree.toLocallyFinite_injective heq
      subst t
      refine ⟨hj, ?_, ?_⟩
      · unfold PlaneForest.size
        omega
      · simpa only [maxDegree_node, hj] using ht
    · rintro ⟨hj, hs, ht⟩
      refine ⟨⟨?_, hj⟩, PlaneTree.node ts, ?_, rfl⟩
      · unfold PlaneForest.size at hs
        omega
      · change (PlaneTree.node ts).maxDegree ∈ A
        simpa only [maxDegree_node, hj] using ht
  change Set.indicator {t | t.toLocallyFinite ∈ sizeEvent (q + 1) ∩
      {T | degree T = j} ∩ (PlaneTree.toLocallyFinite '' {t | t.maxDegree ∈ A})}
      rootWeight (PlaneTree.node ts) = _
  by_cases h : ts.length = j ∧ PlaneForest.size ts = q ∧
      BGW.LocallyFinite.forestMaxDegree ts ∈ {d | max j d ∈ A}
  · rw [Set.indicator_of_mem (show PlaneTree.node ts ∈
        {t | t.toLocallyFinite ∈ sizeEvent (q + 1) ∩ {T | degree T = j} ∩
          (PlaneTree.toLocallyFinite '' {t | t.maxDegree ∈ A})} from hmem.mpr h),
      Set.indicator_of_mem (show ts ∈ {ss : PlaneForest | ss.length = j ∧
        PlaneForest.size ss = q ∧ BGW.LocallyFinite.forestMaxDegree ss ∈ {d | max j d ∈ A}} from h)]
    simp only [rootWeight, PlaneTree.rootDegree_node, PlaneTree.children_node, h.1]
  · rw [Set.indicator_of_notMem (show PlaneTree.node ts ∉
        {t | t.toLocallyFinite ∈ sizeEvent (q + 1) ∩ {T | degree T = j} ∩
          (PlaneTree.toLocallyFinite '' {t | t.maxDegree ∈ A})} from fun hh => h (hmem.mp hh)),
      Set.indicator_of_notMem (show ts ∉ {ss : PlaneForest | ss.length = j ∧
        PlaneForest.size ss = q ∧ BGW.LocallyFinite.forestMaxDegree ss ∈ {d | max j d ∈ A}} from h),
      mul_zero]

private theorem root_mean_finite_positive :
    offspringMean uniformTreeRootOffspring.toMeasure ≠ 0 ∧
      offspringMean uniformTreeRootOffspring.toMeasure ≠ ⊤ := by
  rw [offspringMean, lintegral_countable']
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  constructor
  · intro hzero
    have hle := ENNReal.le_tsum (f := fun k : ℕ =>
      (k : ℝ≥0∞) * uniformTreeRootOffspring k) 1
    rw [hzero, Nat.cast_one, one_mul, uniformTreeRootOffspring_apply] at hle
    norm_num at hle
  · have hterm (k : ℕ) : (k : ℝ≥0∞) * uniformTreeRootOffspring k =
        ENNReal.ofReal (2 * ((k : ℝ) * (1 / 3 : ℝ) ^ k)) := by
      by_cases hk : k = 0
      · subst k
        simp
      · rw [uniformTreeRootOffspring_apply, ite_eq_right hk]
        apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by finiteness)
          (by finiteness)) ENNReal.ofReal_ne_top).mp
        rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity)]
        simp only [ENNReal.toReal_natCast, ENNReal.toReal_ofNat, div_pow, one_pow]
        ring
    simp only [hterm]
    have hsum : Summable (fun k : ℕ => 2 * ((k : ℝ) * (1 / 3 : ℝ) ^ k)) := by
      simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖(1 / 3 : ℝ)‖ < 1 by norm_num [Real.norm_eq_abs])).mul_left (2 : ℝ)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    exact ENNReal.ofReal_ne_top

/-- Eventually, every root-modified conditioned event is dominated by a constant times its mass
under the ordinary conditioned tree law. -/
theorem eventually_rootCond_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      rootModifiedLaw uniformTreeRootOffspring.toMeasure uniformTreeOrdinaryOffspring.toMeasure
          (sizeEvent n) ≠ 0 ∧
        ∀ A : Set Tree,
          (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
            uniformTreeOrdinaryOffspring.toMeasure n).real A ≤
            C * ((bienaymeLaw uniformTreeOrdinaryOffspring.toMeasure)[|sizeEvent n]).real A := by
  let h := ordinary_stableDomain
  let μ := uniformTreeOrdinaryOffspring
  let μ₀ := uniformTreeRootOffspring.toMeasure
  let Z := fun n : ℕ => rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n)
  let Z' := fun n : ℕ => bienaymeLaw μ.toMeasure (sizeEvent n)
  let d := Scalar.stableDensity 2 0
  let a := (offspringMean μ₀).toReal * d
  let C := (d + 1) / (a / 2)
  have hd : 0 < d := Scalar.stableDensity_zero_pos h.alpha_mem
  obtain ⟨hm0, hmfin⟩ := root_mean_finite_positive
  have ha : 0 < a := mul_pos (ENNReal.toReal_pos hm0 hmfin) hd
  have hC : 0 < C := by dsimp [C]; positivity
  have hroot := tendsto_rootModified_sizeNorm (μ₀ := μ₀) μ h ordinary_aperiodic hm0 hmfin
  have hordinary := Attraction.sizeProb_asymp h ordinary_aperiodic
  obtain ⟨N, hN⟩ := Attraction.sizeProb_ne_zero_eventually h ordinary_aperiodic
  have hNZ : ∀ᶠ n : ℕ in atTop, Z' n ≠ 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN n hn
  have hevent : ∀ᶠ n : ℕ in atTop, Z n ≠ 0 ∧ Z' n ≠ 0 ∧ (Z' n).toReal / (Z n).toReal ≤ C := by
    filter_upwards [hroot.eventually (lt_mem_nhds (show a / 2 < a by linarith)),
      hordinary.eventually (gt_mem_nhds (show d < d + 1 by linarith)),
      hNZ, eventually_ge_atTop 1] with n hn h'n hZ' hn1
    change a / 2 < (n : ℝ) * _ * (Z n).toReal at hn
    change (n : ℝ) * _ * (Z' n).toReal < d + 1 at h'n
    have hZ : Z n ≠ 0 := by
      intro hz
      rw [hz, ENNReal.toReal_zero, mul_zero] at hn
      linarith
    refine ⟨hZ, hZ', ?_⟩
    rw [← mul_div_mul_left _ _ (show (n : ℝ) * _ ≠ 0 from
      mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (h.pos _ hn1).ne')]
    exact (div_le_div_of_nonneg_right h'n.le ((half_pos ha).le.trans hn.le)).trans
      (div_le_div_of_nonneg_left (by positivity) (half_pos ha) hn.le)
  refine ⟨5 * C, by positivity, ?_⟩
  filter_upwards [hevent] with n hn
  obtain ⟨hZ, hZ', hnC⟩ := hn
  refine ⟨hZ, fun A => ?_⟩
  have hraw := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)) (rootLaw_subset_le n A)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hraw
  change (rootModifiedCondSize μ₀ μ.toMeasure n A).toReal ≤
    5 * C * (((bienaymeLaw μ.toMeasure)[|sizeEvent n]) A).toReal
  rw [rootModifiedCondSize, cond_apply (measurableSet_sizeEvent _)]
  simp only [cond_apply (measurableSet_sizeEvent _), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (Z n).toReal⁻¹ * (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n ∩ A)).toReal ≤
    5 * C * ((Z' n).toReal⁻¹ * (bienaymeLaw μ.toMeasure (sizeEvent n ∩ A)).toReal)
  have hmass : 0 < (Z n).toReal := ENNReal.toReal_pos hZ (measure_ne_top _ _)
  have hmass' : 0 < (Z' n).toReal := ENNReal.toReal_pos hZ' (measure_ne_top _ _)
  have ha' := (div_le_iff₀ hmass).mp hnC
  rw [inv_mul_eq_div, div_le_iff₀ hmass]
  refine hraw.trans ?_
  let b := (bienaymeLaw μ.toMeasure (sizeEvent n ∩ A)).toReal
  have hcoef : (Z' n).toReal⁻¹ * (Z' n).toReal = 1 := inv_mul_cancel₀ hmass'.ne'
  have hstep := mul_le_mul_of_nonneg_left ha'
    (show 0 ≤ (Z' n).toReal⁻¹ * b by positivity)
  have he : (Z' n).toReal⁻¹ * b * (Z' n).toReal = b := by
    rw [mul_right_comm, hcoef, one_mul]
  rw [he] at hstep
  calc
    5 * b ≤ 5 * ((Z' n).toReal⁻¹ * b * (C * (Z n).toReal)) :=
      mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ = _ := by ring

private theorem forestCond_real (j q : ℕ) (S : Set ℕ) :
    ((forestLaw uniformTreeOrdinaryOffspring j)[|{F | forestSize F = q}]).real
        {F | forestMaxDegree F ∈ S} =
      (BGW.LocallyFinite.forestMaxDegreeWeight
        (fun d => uniformTreeOrdinaryOffspring.toMeasure {d}) j q S /
        forestWeight (fun d => uniformTreeOrdinaryOffspring.toMeasure {d}) j q).toReal := by
  rw [Measure.real_def, cond_apply MeasurableSet.of_discrete,
    show {F | forestSize F = q} ∩ {F | forestMaxDegree F ∈ S} =
      {F | forestSize F = q ∧ forestMaxDegree F ∈ S} by rfl,
    forestLaw_forestMaxDegree, forestLaw_forestSize, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 400000 in
private theorem root_joint_eq (q j : ℕ) (A : Set ℕ) :
    (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real
        ({T | degree T = j} ∩ shapeMaxDegreeEvent A) =
      (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real {T | degree T = j} *
        ((forestLaw uniformTreeOrdinaryOffspring j)[|{F | forestSize F = q}]).real
          {F | forestMaxDegree F ∈ {d | max j d ∈ A}} := by
  let ν := uniformTreeOrdinaryOffspring.toMeasure
  let Z := rootModifiedLaw uniformTreeRootOffspring.toMeasure ν (sizeEvent (q + 1))
  let FW := forestWeight (fun d => ν {d}) j q
  let FM := BGW.LocallyFinite.forestMaxDegreeWeight (fun d => ν {d}) j q {d | max j d ∈ A}
  have hj : (rootModifiedCondSize uniformTreeRootOffspring.toMeasure ν (q + 1)).real
      ({T | degree T = j} ∩ shapeMaxDegreeEvent A) =
        ((uniformTreeRootOffspring.toMeasure {j} * FM) / Z).toReal := by
    rw [Measure.real_def, rootModifiedCondSize, cond_apply (measurableSet_sizeEvent _),
      ← Set.inter_assoc, rootLaw_size_degree_max, ENNReal.div_eq_inv_mul]
  have hd : (rootModifiedCondSize uniformTreeRootOffspring.toMeasure ν (q + 1)).real
      {T | degree T = j} = ((uniformTreeRootOffspring.toMeasure {j} * FW) / Z).toReal := by
    rw [Measure.real_def, rootModifiedCondSize, cond_apply (measurableSet_sizeEvent _),
      rootModifiedLaw_size_inter_degree, ENNReal.div_eq_inv_mul]
  rw [hj, hd, forestCond_real]
  change ((uniformTreeRootOffspring.toMeasure {j} * FM) / Z).toReal =
    ((uniformTreeRootOffspring.toMeasure {j} * FW) / Z).toReal * (FM / FW).toReal
  by_cases hFW : FW.toReal = 0
  · have hle : FM ≤ FW := BGW.LocallyFinite.forestMaxDegreeWeight_le _ _ _ _
    have hFM : FM.toReal = 0 := by
      apply le_antisymm _ (ENNReal.toReal_nonneg)
      exact (ENNReal.toReal_mono (show FW ≠ ∞ from by
        simpa only [FW, ν, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
          using Scalar.forestWeight_ne_top uniformTreeOrdinaryOffspring j q) hle).trans_eq hFW
    simp [ENNReal.toReal_div, ENNReal.toReal_mul, hFM, hFW]
  · simp only [ENNReal.toReal_div, ENNReal.toReal_mul]
    field_simp [hFW]

/-- A fixed-root-degree maximum event is bounded by the root mass times the corresponding
conditioned forest event. -/
theorem root_joint_le (q j : ℕ) (A S : Set ℕ) (hS : {d | max j d ∈ A} ⊆ S) :
    (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real
        ({T | degree T = j} ∩ shapeMaxDegreeEvent A) ≤
      (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real {T | degree T = j} *
        ((forestLaw uniformTreeOrdinaryOffspring j)[|{F | forestSize F = q}]).real
          {F | forestMaxDegree F ∈ S} := by
  rw [root_joint_eq]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  exact measureReal_mono (fun F hF => hS hF)

/-- Splitting at a root-degree cutoff gives a root-tail error and a uniform bounded-root term. -/
theorem root_max_bound_of_joint (q J : ℕ) (A : Set ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hZ : rootModifiedLaw uniformTreeRootOffspring.toMeasure
      uniformTreeOrdinaryOffspring.toMeasure (sizeEvent (q + 1)) ≠ 0)
    (hb : ∀ j : Fin (J + 1),
      (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real
        ({T | degree T = j.1} ∩ shapeMaxDegreeEvent A) ≤
      (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real {T | degree T = j.1} * R) :
    (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real (shapeMaxDegreeEvent A) ≤
      (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real {T | J < degree T} + R := by
  let ν := rootModifiedCondSize uniformTreeRootOffspring.toMeasure
    uniformTreeOrdinaryOffspring.toMeasure (q + 1)
  let E : Fin (J + 1) → Set Tree := fun j => {T | degree T = j.1} ∩ shapeMaxDegreeEvent A
  have hsub : shapeMaxDegreeEvent A ⊆ {T | J < degree T} ∪ ⋃ j, E j := by
    intro T hT
    by_cases hJT : J < degree T
    · exact Set.mem_union_left _ hJT
    · apply Set.mem_union_right
      apply Set.mem_iUnion.mpr
      refine ⟨⟨degree T, by omega⟩, rfl, hT⟩
  have hd : Pairwise (Disjoint on fun j : Fin (J + 1) => {T : Tree | degree T = j.1}) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro T hi hj
    exact hij (Fin.ext (hi.symm.trans hj))
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_rootModifiedCondSize _ _ hZ
  have hsum : (∑ j : Fin (J + 1), ν.real {T | degree T = j.1}) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hd (fun j =>
      continuous_degree.measurable (measurableSet_singleton j.1))
      (fun i => measure_ne_top _ _)]
    exact measureReal_le_one (μ := ν)
  calc
    ν.real (shapeMaxDegreeEvent A) ≤ ν.real ({T | J < degree T} ∪ ⋃ j, E j) :=
      measureReal_mono hsub
    _ ≤ ν.real {T | J < degree T} + ∑ j : Fin (J + 1), ν.real (E j) :=
      (measureReal_union_le _ _).trans
        (add_le_add (le_refl _) (measureReal_iUnion_fintype_le _))
    _ ≤ ν.real {T | J < degree T} + ∑ j : Fin (J + 1), ν.real {T | degree T = j.1} * R := by
      gcongr with j
      exact hb j
    _ = ν.real {T | J < degree T} + (∑ j : Fin (J + 1), ν.real {T | degree T = j.1}) * R := by
      rw [Finset.sum_mul]
    _ ≤ ν.real {T | J < degree T} + R := by
      have := mul_le_mul_of_nonneg_right hsum hR
      simpa only [one_mul] using
        add_le_add (le_refl (ν.real {T | J < degree T})) this

private def ordinaryChain : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | m + 1 => PlaneTree.node [ordinaryChain m]

private theorem ordinaryChain_size (m : ℕ) : (ordinaryChain m).size = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ordinaryChain, ih, Nat.add_comm]

private theorem ordinary_zero_ne_zero :
    uniformTreeOrdinaryOffspring.toMeasure {0} ≠ 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ne_of_gt (by simp [uniformTreeOrdinaryOffspring_zero])

private theorem ordinary_one_ne_zero :
    uniformTreeOrdinaryOffspring.toMeasure {1} ≠ 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    uniformTreeOrdinaryOffspring_apply]
  norm_num

private theorem ordinaryChain_weight_ne_zero (m : ℕ) :
    PlaneTree.weight (fun d => uniformTreeOrdinaryOffspring.toMeasure {d})
      (ordinaryChain m) ≠ 0 := by
  induction m with
  | zero =>
      rw [show ordinaryChain 0 = PlaneTree.leaf from rfl, PlaneTree.weight,
        show PlaneTree.leaf.degrees = [0] from rfl]
      simpa using ordinary_zero_ne_zero
  | succ m ih =>
      rw [ordinaryChain, PlaneTree.weight_node]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact mul_ne_zero ordinary_one_ne_zero ih

/-- Every forest size compatible with the positivity of trees is admissible for the ordinary
shape-law offspring distribution. -/
theorem forest_size_ne_zero (j q : ℕ) (hj : 1 ≤ j) (hjq : j ≤ q) :
    forestLaw uniformTreeOrdinaryOffspring j {F | forestSize F = q} ≠ 0 := by
  rw [forestLaw_forestSize]
  rw [forestWeight]
  rw [ne_eq, ENNReal.tsum_eq_zero]
  push Not
  let ts : PlaneForest := List.replicate (j - 1) PlaneTree.leaf ++ [ordinaryChain (q - j)]
  refine ⟨ts, ?_⟩
  have hlen : ts.length = j := by
    simp [ts]
    omega
  have hsize : PlaneForest.size ts = q := by
    simp [ts, PlaneForest.size, ordinaryChain_size]
    omega
  rw [ite_eq_left ⟨hlen, hsize⟩]
  simp only [ts, List.map_append, List.map_replicate, List.map_singleton, List.prod_append,
    List.prod_replicate, List.prod_singleton]
  apply mul_ne_zero
  · apply pow_ne_zero
    simpa [PlaneTree.weight, PlaneTree.leaf] using ordinary_zero_ne_zero
  · exact ordinaryChain_weight_ne_zero _

/-- Maximum-outdegree shape events are measurable. -/
theorem measurableSet_shapeMaxDegreeEvent (A : Set ℕ) :
    MeasurableSet (shapeMaxDegreeEvent A) := by
  have hset : shapeMaxDegreeEvent A = finiteDegreePairEvent {p | p.1 ∈ A} := by
    ext T
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, rfl, ht⟩
    · rintro ⟨t, rfl, ht⟩
      exact ⟨t, ht, rfl⟩
  rw [hset, finiteDegreePairEvent]
  exact BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _

/-- A tree of size at least two cannot have root degree zero. -/
theorem root_degree_zero (q : ℕ) :
    (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
      uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real {T | degree T = 0} = 0 := by
  rw [Measure.real_def, rootModifiedCondSize, cond_apply (measurableSet_sizeEvent _),
    rootModifiedLaw_size_inter_degree, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    uniformTreeRootOffspring_zero]
  simp

private theorem plane_root_le_max (t : PlaneTree) : t.rootDegree ≤ t.maxDegree := by
  cases t with
  | node ts =>
    simp only [PlaneTree.rootDegree_node, PlaneTree.maxDegree, PlaneTree.degrees_node,
      listMaxDegree, List.toFinset_cons]
    exact Finset.le_sup (f := id) (by simp)

/-- A large ordinary root degree is a large maximum degree under size conditioning. -/
theorem ordinary_high_le (q J : ℕ) :
    ((bienaymeLaw uniformTreeOrdinaryOffspring.toMeasure)[|sizeEvent (q + 1)]).real
        {T | J < degree T} ≤
      ((bienaymeLaw uniformTreeOrdinaryOffspring.toMeasure)[|sizeEvent (q + 1)]).real
        (shapeMaxDegreeEvent (Set.Ici (J + 1))) := by
  rw [Measure.real_def, Measure.real_def, cond_apply (measurableSet_sizeEvent _),
    cond_apply (measurableSet_sizeEvent _)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro T hT
  obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT.1.1
  refine ⟨hT.1, t, ?_, rfl⟩
  change J + 1 ≤ t.maxDegree
  have hroot : J < t.rootDegree := by
    rw [← PlaneTree.degree_toLocallyFinite]
    exact hT.2
  exact (Nat.succ_le_of_lt hroot).trans (plane_root_le_max t)

/-- The shape of a uniform noncrossing tree has the root-modified conditioned law. -/
theorem uniform_shape_measure {n : ℕ} (hn : 2 ≤ n) (A : Set Tree) (hA : MeasurableSet A) :
    uniformNoncrossingProb {θ : NoncrossingTree n | (shape (by omega) θ).toLocallyFinite ∈ A} =
      (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure n).real A := by
  have hp : 0 < n := by omega
  rw [uniformProb_eq_pmf (n := n) hp, Measure.real_def]
  let g : NoncrossingTree n → Tree := fun θ => (shape hp θ).toLocallyFinite
  change ((uniformNoncrossingTreePMF n hp).toMeasure (g ⁻¹' A)).toReal = _
  rw [← Measure.map_apply (f := g) (by fun_prop) hA]
  rw [PMF.toMeasure_map _ _ (by fun_prop)]
  rw [show ((uniformNoncrossingTreePMF n hp).map g).toMeasure =
      rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure n by
    exact map_uniformNoncrossingTreePMF_shape hn]
  rfl
end StableBGWTailBounds.Theorem20
