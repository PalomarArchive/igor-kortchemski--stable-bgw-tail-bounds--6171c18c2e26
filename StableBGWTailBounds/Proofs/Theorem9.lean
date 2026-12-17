/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.WalkTransfer
import BGW.StableTrees.Scalar.ConditionedSupremumTail

/-!
# Proof of Theorem 9

Tail bound for the maximum of the walk conditioned on `ζ_1 = n`, transferred from the library's
conditioned-supremum estimate.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

/-- Theorem 9 (`thm:borneW`): tail of the maximum of the walk conditioned on `ζ_1 = n`. -/
theorem theorem9_proof (h : StableDomain μ α B) {δ : ℝ} (hδ : 0 < δ)
    (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ,
      stepsLaw μ {ω | hittingTime 1 ω = n} ≠ 0 →
      ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).real
          {ω | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ (walk ω i : ℝ)} ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, H⟩ :=
    Scalar.exists_conditionedWalkSupremum_tail_bounds h hδ hδα
  refine ⟨C₁, C₂, hC₁, hC₂, fun u hu n hn => ?_⟩
  have hn' : bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 := by
    rw [← pi_countExcursions μ.toMeasure n, ← countForestCodes_one,
      ← stepsLaw_hittingTime_mass]
    exact hn
  let E : Set (ℕ → ℕ) :=
    {ω | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ (walk ω i : ℝ)}
  let A : Set (Fin n → ℕ) :=
    {v | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ ((((stepWord v).take i).sum : ℤ) : ℝ)}
  have hE : E = (fun ω (i : Fin n) => ω i) ⁻¹' A := by
    ext ω
    constructor
    · rintro ⟨i, hi, hin, h⟩
      exact ⟨i, hi, hin, by rwa [walk_eq_sum_take ω hin] at h⟩
    · rintro ⟨i, hi, hin, h⟩
      exact ⟨i, hi, hin, by rwa [walk_eq_sum_take ω hin]⟩
  change ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).real E ≤ _
  rw [measureReal_def, hE, ← Measure.map_apply (by fun_prop)
    (Set.to_countable _).measurableSet, cond_stepsLaw_hittingTime_map_counts,
    countForestCodes_one, ← measureReal_def]
  refine (measureReal_mono ?_).trans (H n u hn' hu)
  rintro v ⟨i, hi, hin, h⟩
  exact ⟨i, hin, h⟩

end StableBGWTailBounds
