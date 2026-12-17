/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.ForestTransfer
public import BGW.Combinatorics.NonCrossingTree.ShapeLaw
import BGW.LocallyFinite.ForestDegreeBounds
import BGW.Laminations.NoncrossingTreeCoding

/-!
# Maximum degree in uniform noncrossing trees

Measure-theoretic bridges between the uniform finite law, the root-modified shape law and
ordered forests.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite
open BGW.Combinatorics.NonCrossingTree
open scoped ENNReal BigOperators

namespace StableBGWTailBounds.Theorem20

local instance noncrossingMeasurableSpace (n : ℕ) : MeasurableSpace (NoncrossingTree n) := ⊤

local instance noncrossingDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (NoncrossingTree n) := ⟨fun _ => trivial⟩

private theorem ordinary_real (k : ℕ) :
    (uniformTreeOrdinaryOffspring k).toReal = (4 / 9 : ℝ) * (k + 1) * (1 / 3 : ℝ) ^ k := by
  rw [uniformTreeOrdinaryOffspring_apply, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow]
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_natCast, ENNReal.toReal_one]
  rw [pow_add, div_pow]
  ring

private theorem ordinary_critical : IsCritical uniformTreeOrdinaryOffspring := by
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hr
  have hsum : HasSum (fun k : ℕ => (k : ℝ) * (uniformTreeOrdinaryOffspring k).toReal) 1 := by
    convert ((h2.add h1).mul_left (4 / 9 : ℝ)).congr_fun ?_ using 1
    · norm_num
    · intro k
      rw [ordinary_real]
      ring
  have hh := ENNReal.tsum_toReal_eq (fun k : ℕ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (uniformTreeOrdinaryOffspring.apply_ne_top k))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, hsum.tsum_eq] at hh
  unfold IsCritical
  by_contra hne
  rcases (ENNReal.toReal_eq_toReal_iff _ _).mp (hh.trans ENNReal.toReal_one.symm) with hm | hm
  · exact hne hm
  · simp at hm

private theorem ordinary_one_ne_one : uniformTreeOrdinaryOffspring 1 ≠ 1 := by
  intro h
  have hz := congrArg ENNReal.toReal h
  rw [ordinary_real] at hz
  norm_num at hz

private theorem ordinary_memLp :
    MemLp (fun j : ℕ => (j : ℝ)) 2 uniformTreeOrdinaryOffspring.toMeasure := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hs : Summable (fun k : ℕ =>
      (uniformTreeOrdinaryOffspring k).toReal * ‖(k : ℝ) ^ 2‖) := by
    refine (((summable_pow_mul_geometric_of_norm_lt_one 3 hr).add
      (summable_pow_mul_geometric_of_norm_lt_one 2 hr)).mul_left (4 / 9 : ℝ)).congr ?_
    intro k
    rw [ordinary_real, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  have hi := integrable_sum_dirac (x := fun k : ℕ => k)
    uniformTreeOrdinaryOffspring.apply_ne_top hs
  rw [← Measure.sum_smul_dirac uniformTreeOrdinaryOffspring.toMeasure]
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hi

/-- The ordinary shape-law offspring distribution is aperiodic. -/
theorem ordinary_aperiodic : Attraction.Aperiodic uniformTreeOrdinaryOffspring := by
  apply (Attraction.aperiodic_iff_latticeSpan_eq_one ordinary_critical ordinary_one_ne_one).mpr
  apply Nat.dvd_one.mp
  apply Int.natCast_dvd_natCast.mp
  apply Scalar.latticeSpan_dvd_of_ne_zero ordinary_critical ordinary_one_ne_one (i := 1)
  intro he
  have hz := congrArg ENNReal.toReal he
  rw [ordinary_real] at hz
  norm_num at hz

/-- The ordinary shape-law offspring law satisfies the project's support-based aperiodicity
definition. -/
theorem ordinary_project_aperiodic : Aperiodic uniformTreeOrdinaryOffspring := by
  have hset : {z : ℤ | ∃ k : ℕ, uniformTreeOrdinaryOffspring k ≠ 0 ∧ z = k} =
      ((↑) : ℕ → ℤ) '' {j : ℕ | uniformTreeOrdinaryOffspring j ≠ 0} := by
    ext z
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, rfl⟩
  change AddSubgroup.closure {z : ℤ | ∃ k : ℕ,
    uniformTreeOrdinaryOffspring k ≠ 0 ∧ z = k} = ⊤
  rw [hset]
  exact ordinary_aperiodic

/-- Finite-variance stable attraction of the ordinary shape-law offspring distribution. -/
theorem ordinary_stableDomain :
    StableDomain uniformTreeOrdinaryOffspring 2 (fun n : ℕ =>
      (Real.sqrt (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw uniformTreeOrdinaryOffspring) /
        Real.sqrt 2) * Real.sqrt n) :=
  Scalar.stableDomain_of_finiteVariance ordinary_critical ordinary_one_ne_one ordinary_memLp

/-- Exact upper tail `(eq:mu)` of the ordinary shape-law offspring distribution. -/
theorem ordinary_tail_formula (k : ℕ) :
    uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k) =
      (3 + 2 * k : ℝ) / 3 ^ (k + 1) := by
  let f : ℕ → ℝ := fun j => (4 / 9 : ℝ) * (j + 1) * (1 / 3 : ℝ) ^ j
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hf : Summable f := by
    exact ((summable_pow_mul_geometric_of_norm_lt_one 0 hr).add
      (summable_pow_mul_geometric_of_norm_lt_one 1 hr)).mul_left (4 / 9 : ℝ) |>.congr
        (fun j => by dsimp [f]; ring)
  rw [Measure.real_def, PMF.toMeasure_apply _ MeasurableSet.of_discrete,
    ENNReal.tsum_toReal_eq (fun j => by
      by_cases hj : j ∈ Set.Ici k
      · simp only [Set.indicator_of_mem hj]
        exact uniformTreeOrdinaryOffspring.apply_ne_top j
      · simp [Set.indicator, hj])]
  have hto (j : ℕ) : ((Set.Ici k).indicator uniformTreeOrdinaryOffspring j).toReal =
      Set.indicator (Set.Ici k) f j := by
    by_cases hj : j ∈ Set.Ici k <;> simp [Set.indicator, hj, ordinary_real, f]
  simp_rw [hto]
  rw [← (hf.indicator (Set.Ici k)).sum_add_tsum_nat_add k]
  have hzero : (∑ j ∈ Finset.range k, Set.indicator (Set.Ici k) f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    apply Set.indicator_of_notMem
    exact not_le_of_gt (Finset.mem_range.mp hj)
  rw [hzero, zero_add]
  have hshift : (∑' j, Set.indicator (Set.Ici k) f (j + k)) = ∑' j, f (k + j) := by
    apply tsum_congr
    intro j
    have hj : k ≤ j + k := by omega
    rw [Set.indicator_of_mem (show j + k ∈ Set.Ici k from hj), Nat.add_comm]
  rw [hshift]
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hsum := (((hg.mul_left ((k : ℝ) + 1)).add hn).mul_left
    ((4 / 9 : ℝ) * (1 / 3 : ℝ) ^ k))
  calc
    (∑' (j : ℕ), f (k + j)) = ∑' (j : ℕ), (4 / 9 : ℝ) * (1 / 3 : ℝ) ^ k *
        (((k : ℝ) + 1) * (1 / 3 : ℝ) ^ j + (j : ℝ) * (1 / 3 : ℝ) ^ j) := by
      apply tsum_congr
      intro j
      dsimp [f]
      rw [pow_add]
      push_cast
      ring
    _ = (4 / 9 : ℝ) * (1 / 3 : ℝ) ^ k *
        (((k : ℝ) + 1) * (1 - 1 / 3 : ℝ)⁻¹ + (1 / 3 : ℝ) / (1 - 1 / 3 : ℝ) ^ 2) :=
      hsum.tsum_eq
    _ = _ := by
      have hpow : (1 / 3 : ℝ) ^ k * 3 ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      field_simp
      linear_combination (72 * (k : ℝ) + 108) * hpow

/-- The modified root atom is at most five times the ordinary offspring atom. -/
theorem root_atom_le (k : ℕ) :
    uniformTreeRootOffspring k ≤ 5 * uniformTreeOrdinaryOffspring k := by
  apply (ENNReal.toReal_le_toReal (uniformTreeRootOffspring.apply_ne_top k)
    (ENNReal.mul_ne_top (by finiteness) (uniformTreeOrdinaryOffspring.apply_ne_top _))).mp
  rw [ENNReal.toReal_mul, ordinary_real, uniformTreeRootOffspring_apply]
  by_cases hk : k = 0
  · subst k
    norm_num
  · rw [ite_eq_right hk, ENNReal.toReal_div, ENNReal.toReal_pow]
    simp only [ENNReal.toReal_ofNat]
    have he : (2 : ℝ) / 3 ^ k = 2 * (1 / 3 : ℝ) ^ k := by
      simp only [div_eq_mul_inv, one_mul, inv_pow]
    rw [he]
    have h0 : 0 ≤ (1 / 3 : ℝ) ^ k := by positivity
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    norm_num [ENNReal.toReal_ofNat]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h0]

/-- The cardinality ratio is the real mass under the uniform noncrossing-tree PMF. -/
theorem uniformProb_eq_pmf {n : ℕ} (hn : 0 < n) (A : Set (NoncrossingTree n)) :
    uniformNoncrossingProb A = (uniformNoncrossingTreePMF n hn).toMeasure.real A := by
  classical
  rw [uniformNoncrossingProb, Measure.real_def, PMF.toMeasure_apply_fintype]
  have ht (θ : NoncrossingTree n) :
      uniformNoncrossingTreePMF n hn θ = (Fintype.card (NoncrossingTree n) : ℝ≥0∞)⁻¹ := by
    unfold uniformNoncrossingTreePMF simplyGeneratedNoncrossingTreePMF
      BGW.Probability.weightedFinitePMFNNReal
    rw [BGW.Probability.weightedFinitePMF_apply]
    simp [noncrossingTreeWeight, planeShapeWeight]
  have hAc : (Finset.univ.filter fun θ : NoncrossingTree n => θ ∈ A).card = A.ncard := by
    rw [Set.ncard_eq_toFinset_card A]
    congr 1
    ext θ
    simp
  have hUc : (Set.univ : Set (NoncrossingTree n)).ncard = Fintype.card (NoncrossingTree n) := by
    simp
  have hsum : (∑ θ : NoncrossingTree n, A.indicator (uniformNoncrossingTreePMF n hn) θ) =
      ((Finset.univ.filter fun θ : NoncrossingTree n => θ ∈ A).card : ℝ≥0∞) *
        (Fintype.card (NoncrossingTree n) : ℝ≥0∞)⁻¹ := by
    simp_rw [Set.indicator, ht]
    simp only [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, add_zero]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, hAc, hUc, div_eq_mul_inv, mul_comm]

end StableBGWTailBounds.Theorem20
