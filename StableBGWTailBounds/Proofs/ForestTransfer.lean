/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
public import BGW.LocallyFinite.ForestDegreeBounds
public import BGW.StableTrees.Attraction.Defs
import BGW.LocallyFinite.Normalization

/-!
# Transfer between the two encodings of forest laws

Identifies the product atomic law on finite plane forests with the forest weights used by the
library `BGW`.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite
open scoped ENNReal BigOperators

namespace StableBGWTailBounds

private theorem bgwLaw_singleton (μ : PMF ℕ) (t : PlaneTree) :
    bgwLaw μ {t} = PlaneTree.weight (fun k => μ k) t :=
  Measure.sum_smul_dirac_singleton

private theorem weight_lt_top (μ : PMF ℕ) (t : PlaneTree) :
    PlaneTree.weight (fun k => μ.toMeasure {k}) t < ∞ := by
  unfold PlaneTree.weight
  induction t.degrees with
  | nil => simp
  | cons d ds ih =>
      simp only [List.map_cons, List.prod_cons]
      exact ENNReal.mul_lt_top (by simp) ih

private theorem sigmaFinite_bgwLaw (μ : PMF ℕ) : SigmaFinite (bgwLaw μ) := by
  rw [Measure.sigmaFinite_iff_measure_singleton_lt_top]
  intro t
  rw [bgwLaw_singleton]
  have hw : (fun k => (μ k : ℝ≥0∞)) = fun d => μ.toMeasure {d} := by
    funext d
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton d)]
  change PlaneTree.weight (fun k => (μ k : ℝ≥0∞)) t < ∞
  rw [hw]
  exact weight_lt_top μ t

private theorem forestLaw_eq_sum (μ : PMF ℕ) (j : ℕ) :
    forestLaw μ j = Measure.sum fun F : Fin j → PlaneTree =>
      (∏ i, PlaneTree.weight (fun d => μ.toMeasure {d}) (F i)) • Measure.dirac F := by
  let _ : SigmaFinite (bgwLaw μ) := sigmaFinite_bgwLaw μ
  apply Measure.ext_of_singleton
  intro F
  rw [Measure.sum_smul_dirac_singleton]
  have hw : (fun k => (μ k : ℝ≥0∞)) = fun d => μ.toMeasure {d} := by
    funext d
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton d)]
  simp only [forestLaw, Measure.pi_singleton, bgwLaw_singleton, hw]

open scoped Classical in
private theorem forestLaw_apply_tsum (μ : PMF ℕ) (j : ℕ) (A : Set (Fin j → PlaneTree)) :
    forestLaw μ j A = ∑' F : Fin j → PlaneTree,
      if F ∈ A then ∏ i, PlaneTree.weight (fun d => μ.toMeasure {d}) (F i) else 0 := by
  classical
  rw [forestLaw_eq_sum, Measure.sum_apply _ MeasurableSet.of_discrete]
  apply tsum_congr
  intro F
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases hF : F ∈ A <;> simp [hF]

private theorem forestSize_ofFn {j : ℕ} (F : Fin j → PlaneTree) :
    PlaneForest.size (List.ofFn F) = forestSize F := by
  simp [PlaneForest.size, forestSize, List.sum_ofFn]

private theorem forestMaxDegree_ofFn {j : ℕ} (F : Fin j → PlaneTree) :
    BGW.LocallyFinite.forestMaxDegree (List.ofFn F) = forestMaxDegree F := by
  classical
  simp only [BGW.LocallyFinite.forestMaxDegree,
    BGW.Probability.WordStatistics.listMaxDegree, PlaneForest.degrees, List.map_ofFn,
    StableBGWTailBounds.forestMaxDegree, PlaneTree.maxDegree]
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    simp only [List.mem_toFinset, List.mem_flatten, List.mem_ofFn] at hd
    obtain ⟨ds, ⟨i, rfl⟩, hd⟩ := hd
    change d ≤ Finset.univ.sup fun i => (F i).degrees.toFinset.sup id
    calc
      d ≤ (F i).degrees.toFinset.sup id := Finset.le_sup (f := id) (List.mem_toFinset.mpr hd)
      _ ≤ Finset.univ.sup fun i => (F i).degrees.toFinset.sup id :=
        Finset.le_sup (f := fun i => (F i).degrees.toFinset.sup id) (Finset.mem_univ i)
  · apply Finset.sup_le
    intro i _
    apply Finset.sup_le
    intro d hd
    apply Finset.le_sup (f := id)
    simp only [List.mem_toFinset, List.mem_flatten, List.mem_ofFn]
    exact ⟨(F i).degrees, ⟨i, rfl⟩, List.mem_toFinset.mp hd⟩

private theorem forestWeight_eq_tsum_fin (w : ℕ → ℝ≥0∞) (j n : ℕ) :
    forestWeight w j n = ∑' F : Fin j → PlaneTree,
      if forestSize F = n then ∏ i, PlaneTree.weight w (F i) else 0 := by
  classical
  unfold forestWeight
  rw [← List.equivSigmaTuple.symm.tsum_eq, ENNReal.tsum_sigma']
  have h : ∀ k : ℕ, (∑' F : Fin k → PlaneTree,
      if (List.ofFn F).length = j ∧ PlaneForest.size (List.ofFn F) = n then
        ((List.ofFn F).map (PlaneTree.weight w)).prod else 0) =
      if k = j then ∑' F : Fin j → PlaneTree,
        if forestSize F = n then ∏ i, PlaneTree.weight w (F i) else 0 else 0 := by
    intro k
    by_cases hk : k = j
    · subst k
      simp only [List.length_ofFn, true_and, List.map_ofFn, List.prod_ofFn, forestSize_ofFn, Function.comp_apply, ite_true]
    · simp [hk]
  simp only [List.equivSigmaTuple_symm_apply]
  simp_rw [h]
  exact tsum_ite_eq j _

/-- The product law assigns the library's forest weight to the exact total-size event. -/
theorem forestLaw_forestSize (μ : PMF ℕ) (j n : ℕ) :
    forestLaw μ j {F | forestSize F = n} = forestWeight (fun d => μ.toMeasure {d}) j n := by
  rw [forestLaw_apply_tsum, forestWeight_eq_tsum_fin]
  apply tsum_congr
  intro F
  by_cases hF : forestSize F = n <;> simp [hF]

open scoped Classical in
private theorem forestMaxDegreeWeight_eq_tsum_fin (w : ℕ → ℝ≥0∞) (j n : ℕ) (S : Set ℕ) :
    forestMaxDegreeWeight w j n S = ∑' F : Fin j → PlaneTree,
      if forestSize F = n ∧ forestMaxDegree F ∈ S then
        ∏ i, PlaneTree.weight w (F i) else 0 := by
  classical
  unfold forestMaxDegreeWeight
  simp only [Set.indicator_apply]
  rw [← List.equivSigmaTuple.symm.tsum_eq, ENNReal.tsum_sigma']
  have h : ∀ k : ℕ, (∑' F : Fin k → PlaneTree,
      if (List.ofFn F).length = j ∧ PlaneForest.size (List.ofFn F) = n ∧
          BGW.LocallyFinite.forestMaxDegree (List.ofFn F) ∈ S then
        ((List.ofFn F).map (PlaneTree.weight w)).prod else 0) =
      if k = j then ∑' F : Fin j → PlaneTree,
        if forestSize F = n ∧ forestMaxDegree F ∈ S then
          ∏ i, PlaneTree.weight w (F i) else 0 else 0 := by
    intro k
    by_cases hk : k = j
    · subst k
      simp only [List.length_ofFn, true_and, List.map_ofFn, List.prod_ofFn,
        forestSize_ofFn, forestMaxDegree_ofFn, Function.comp_apply, ite_true]
    · simp [hk]
  simp only [List.equivSigmaTuple_symm_apply, Set.mem_ofPred_eq]
  rw [tsum_congr h]
  exact tsum_ite_eq j _

/-- The product law assigns the degree-restricted library weight to a forest event. -/
theorem forestLaw_forestMaxDegree (μ : PMF ℕ) (j n : ℕ) (S : Set ℕ) :
    forestLaw μ j {F | forestSize F = n ∧ forestMaxDegree F ∈ S} =
      forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n S := by
  rw [forestLaw_apply_tsum, forestMaxDegreeWeight_eq_tsum_fin]
  apply tsum_congr
  intro F
  by_cases hF : forestSize F = n ∧ forestMaxDegree F ∈ S <;> simp [hF]

/-- Evaluation at the unique coordinate identifies a one-tree forest with its tree. -/
theorem forestLaw_one_map (μ : PMF ℕ) :
    (forestLaw μ 1).map (fun F => F 0) = bgwLaw μ := by
  let _ : SigmaFinite (bgwLaw μ) := sigmaFinite_bgwLaw μ
  rw [forestLaw, Measure.pi_map_eval]
  simp

/-- The image of a measurable event under the one-tree forest equivalence has the tree mass. -/
theorem forestLaw_one_apply (μ : PMF ℕ) (A : Set PlaneTree) :
    forestLaw μ 1 {F | F 0 ∈ A} = bgwLaw μ A := by
  rw [← forestLaw_one_map μ, Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete]
  rfl

/-- For a critical nondegenerate law, the finite-tree law is a probability measure. -/
theorem isProbabilityMeasure_bgwLaw {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    IsProbabilityMeasure (bgwLaw μ) := by
  refine ⟨?_⟩
  rw [show (Set.univ : Set PlaneTree) = {t | True} by rfl, show (1 : ℝ≥0∞) = ∑' t : PlaneTree,
    PlaneTree.weight (fun d => μ.toMeasure {d}) t by
      symm
      apply BGW.LocallyFinite.tsum_weight_eq_one
      · rw [isCritical_iff_offspringMean_eq_one μ] at hc
        exact hc.le
      · simpa only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton 1)] using hne]
  rw [bgwLaw, Measure.sum_apply _ MeasurableSet.of_discrete]
  apply tsum_congr
  intro t
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp only [Set.indicator_of_mem (show t ∈ {t | True} from trivial), Pi.one_apply, smul_eq_mul, mul_one]
  have hw : (fun k => (μ k : ℝ≥0∞)) = fun d => μ.toMeasure {d} := by
    funext d
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton d)]
  rw [← hw]

/-- Support-generated aperiodicity in the project is lattice span one. -/
theorem latticeSpan_eq_one_of_aperiodic {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hap : StableBGWTailBounds.Aperiodic μ) : Scalar.latticeSpan μ = 1 := by
  apply (BGW.StableTrees.Attraction.aperiodic_iff_latticeSpan_eq_one hc hne).mp
  have hset : {z : ℤ | ∃ k : ℕ, μ k ≠ 0 ∧ z = k} =
      ((↑) : ℕ → ℤ) '' {j : ℕ | μ j ≠ 0} := by
    ext z
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, rfl⟩
  change AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | μ j ≠ 0}) = ⊤
  rw [← hset]
  exact hap

end StableBGWTailBounds
