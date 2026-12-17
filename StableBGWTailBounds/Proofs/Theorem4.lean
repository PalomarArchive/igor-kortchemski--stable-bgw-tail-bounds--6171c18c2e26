/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.ForestTransfer
import BGW.StableTrees.Scalar.ForestDegreeTails

/-!
# Proof of Theorem 4

Both tails of the maximum outdegree of a forest conditioned on its size, uniformly in the number of
trees, transferred from the library's estimate for the product forest law.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite BGW.Probability
open scoped ENNReal BigOperators

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

private theorem cond_forestLaw_real_maxDegree (μ : PMF ℕ) (j n : ℕ) (S : Set ℕ) :
    ((forestLaw μ j)[|{F | forestSize F = n}]).real {F | forestMaxDegree F ∈ S} =
      (forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n S /
        forestWeight (fun d => μ.toMeasure {d}) j n).toReal := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete,
    show {F | forestSize F = n} ∩ {F | forestMaxDegree F ∈ S} =
      {F | forestSize F = n ∧ forestMaxDegree F ∈ S} by rfl,
    forestLaw_forestMaxDegree, forestLaw_forestSize, div_eq_mul_inv, mul_comm]

/-- Theorem 4 (`thm:degree2`), transferred to the product atomic forest law. -/
theorem theorem4_proof (h : StableDomain μ α B) (hap : Aperiodic μ) {M : ℝ} (hM : 0 < M) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ M * B n → forestLaw μ j {F | forestSize F = n} ≠ 0 →
        ((forestLaw μ j)[|{F | forestSize F = n}]).real {F | forestMaxDegree F ≤ k} ≤
            C₁ * Real.exp (-C₂ * n * μ.toMeasure.real (Set.Ici (k + 1))) ∧
          ((forestLaw μ j)[|{F | forestSize F = n}]).real {F | k ≤ forestMaxDegree F} ≤
            C₁ * n * μ.toMeasure.real (Set.Ici k) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := Scalar.exists_forestMaxDegree_tail_bounds h
    (latticeSpan_eq_one_of_aperiodic h.critical h.nondegenerate hap) hM
  refine ⟨C₁, C₂, hC₁, hC₂, fun n k hn hk j hj hjM _ => ?_⟩
  have hb' := hb n k j hn hk hj hjM
  rw [show {F : Fin j → PlaneTree | forestMaxDegree F ≤ k} =
      {F | forestMaxDegree F ∈ Set.Iic k} by rfl,
    show {F : Fin j → PlaneTree | k ≤ forestMaxDegree F} =
      {F | forestMaxDegree F ∈ Set.Ici k} by rfl,
    cond_forestLaw_real_maxDegree, cond_forestLaw_real_maxDegree]
  simpa only [upperTail, measureReal_def, Set.Ici] using hb'

end StableBGWTailBounds
