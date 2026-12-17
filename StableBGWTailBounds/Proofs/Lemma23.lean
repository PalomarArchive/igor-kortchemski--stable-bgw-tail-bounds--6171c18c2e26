/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Proofs.SizeScale
import StableBGWTailBounds.Proofs.SurvivingTransfer
import BGW.Spine.OffSpineMoments

/-!
# Proof of Lemma 23

Transport of the off-spine reciprocal estimate through the branching-count law.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite Filter Set
open BGW.Spine
open scoped ENNReal Topology

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

private theorem integrable_capped_sizeScale_inv (h : StableDomain μ α B) (A : Set ℕ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Integrable (A.indicator fun k : ℕ => 1 / sizeScale μ α k) ν := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable
  filter_upwards [] with k
  by_cases hk : k ∈ A
  · have hs : 0 < sizeScale μ α k := sizeScale_pos h k
    rw [Set.indicator_of_mem hk, Real.norm_of_nonneg (by positivity)]
    exact (div_le_one hs).mpr (one_le_sizeScale h k)
  · simp [Set.indicator_of_notMem hk]

private theorem integrable_capped_inverseNorming_inv (A : Set ℕ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Integrable (A.indicator fun k : ℕ =>
      1 / (Scalar.inverseNorming B (k : ℝ) : ℝ)) ν := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable
  filter_upwards [] with k
  by_cases hk : k ∈ A
  · have hI : 0 < (Scalar.inverseNorming B (k : ℝ) : ℝ) := by
      exact_mod_cast Scalar.one_le_inverseNorming B (k : ℝ)
    rw [Set.indicator_of_mem hk, Real.norm_of_nonneg (by positivity)]
    apply (div_le_one hI).mpr
    exact_mod_cast Scalar.one_le_inverseNorming B (k : ℝ)
  · simp [Set.indicator_of_notMem hk]

/-- Lemma 23 (`lem:exp`): the second expectation of Lemma 22. -/
theorem lemma23_proof (h : StableDomain μ α B) {δ : ℝ} (hδ : 1 < δ) (hδα : δ < α) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (u : ℝ) (n g : ℕ), 1 ≤ n → 2 ≤ u → u ≤ B n →
      2 * g * B n = u * n →
      n * ∫ T in {T | (survivingBranchCount T g : ℝ) ≤ u ^ (δ - 1) * B n},
          1 / sizeScale μ α (survivingBranchCount T g) ∂survivingTreeLaw μ h.critical ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨D, hD, hDcomp⟩ := exists_inv_sizeScale_le_inverseNorming h
  obtain ⟨A₁, A₂, hA₁, hA₂, hbound⟩ :=
    Spine.exists_offSpine_inverseNorming_bound h hδ hδα
  refine ⟨D * A₁, A₂, mul_pos hD hA₁, hA₂, fun u n g hn hu huB hg => ?_⟩
  let cap := u ^ (δ - 1) * B n
  let A : Set ℕ := {k | (k : ℝ) ≤ cap}
  let ρ := spineBranchingLaw μ h.critical g
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hmap : (∫ T in {T | (survivingBranchCount T g : ℝ) ≤ cap},
      1 / sizeScale μ α (survivingBranchCount T g) ∂survivingTreeLaw μ h.critical) =
      ∫ k in A, 1 / sizeScale μ α k ∂ρ := by
    dsimp only [ρ]
    rw [← survivingTreeLaw_map_branchCount h.critical g]
    symm
    exact setIntegral_map hA (measurable_of_countable _).aestronglyMeasurable
      (measurable_survivingBranchCount g).aemeasurable
  rw [show {T | (survivingBranchCount T g : ℝ) ≤ u ^ (δ - 1) * B n} =
    {T | (survivingBranchCount T g : ℝ) ≤ cap} from rfl, hmap]
  have hb := hbound n g u hn hu huB hg
  let J := ∫⁻ k : ℕ,
    (if (k : ℝ) ≤ cap then ENNReal.ofReal
      (1 / (Scalar.inverseNorming B (k : ℝ) : ℝ)) else 0) ∂ρ
  have hJ : J = ∫⁻ k : ℕ,
    (if (k : ℝ) ≤ cap then ENNReal.ofReal
      (1 / (Scalar.inverseNorming B (k : ℝ) : ℝ)) else 0) ∂spineBranchingLaw μ h.critical g := rfl
  change (n : ℝ≥0∞) * J ≤ ENNReal.ofReal (A₁ * Real.exp (-A₂ * u ^ δ)) at hb
  have hmeas : AEMeasurable (fun k : ℕ => if (k : ℝ) ≤ cap then ENNReal.ofReal
      (1 / (Scalar.inverseNorming B (k : ℝ) : ℝ)) else 0) ρ :=
    (measurable_of_countable _).aemeasurable
  have hfin : ∀ᵐ k : ℕ ∂ρ, (if (k : ℝ) ≤ cap then ENNReal.ofReal
      (1 / (Scalar.inverseNorming B (k : ℝ) : ℝ)) else 0) < ∞ := by
    filter_upwards [] with k
    split_ifs <;> simp
  have hJreal : J.toReal = ∫ k in A, 1 / (Scalar.inverseNorming B (k : ℝ) : ℝ) ∂ρ := by
    calc
      J.toReal = ∫ k, (if (k : ℝ) ≤ cap then ENNReal.ofReal
          (1 / (Scalar.inverseNorming B (k : ℝ) : ℝ)) else 0).toReal ∂ρ :=
        (integral_toReal hmeas hfin).symm
      _ = ∫ k, A.indicator (fun k : ℕ =>
          1 / (Scalar.inverseNorming B (k : ℝ) : ℝ)) k ∂ρ := by
        apply integral_congr_ae
        filter_upwards [] with k
        by_cases hk : (k : ℝ) ≤ cap <;> simp [A, Set.indicator, hk]
      _ = _ := integral_indicator hA
  have hbR : (n : ℝ) * (∫ k in A, 1 / (Scalar.inverseNorming B (k : ℝ) : ℝ) ∂ρ) ≤
      A₁ * Real.exp (-A₂ * u ^ δ) := by
    have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_mul, hJreal, ENNReal.toReal_ofReal (by positivity)] at hb'
    simpa using hb'
  have hIntS := integrable_capped_sizeScale_inv h A ρ
  have hIntI := integrable_capped_inverseNorming_inv (B := B) A ρ
  have hIntS' : IntegrableOn (fun k : ℕ => 1 / sizeScale μ α k) A ρ := by
    rw [← integrable_indicator_iff hA]
    exact hIntS
  have hIntI' : IntegrableOn (fun k : ℕ => 1 / (Scalar.inverseNorming B (k : ℝ) : ℝ)) A ρ := by
    rw [← integrable_indicator_iff hA]
    exact hIntI
  have hIntD : IntegrableOn (fun k : ℕ =>
      D * (1 / (Scalar.inverseNorming B (k : ℝ) : ℝ))) A ρ := hIntI'.const_mul D
  calc
    (n : ℝ) * (∫ k in A, 1 / sizeScale μ α k ∂ρ) ≤
        (n : ℝ) * ∫ k in A, D * (1 / (Scalar.inverseNorming B (k : ℝ) : ℝ)) ∂ρ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      exact setIntegral_mono_on hIntS' hIntD hA fun k _ => hDcomp k
    _ = D * ((n : ℝ) * ∫ k in A, 1 / (Scalar.inverseNorming B (k : ℝ) : ℝ) ∂ρ) := by
      rw [integral_const_mul]
      ring
    _ ≤ D * (A₁ * Real.exp (-A₂ * u ^ δ)) := mul_le_mul_of_nonneg_left hbR hD.le
    _ = D * A₁ * Real.exp (-A₂ * u ^ δ) := by ring

end StableBGWTailBounds
