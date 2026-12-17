/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.WalkTransfer
import BGW.StableTrees.Scalar.WalkMinimumTail

/-!
# Proof of Proposition 8

Tail bound for the minimum of the random walk over the first `n` steps, transferred from the
library's walk-minimum estimate.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

/-- Proposition 8 (`prop:devRW`): tail of the minimum of the walk. -/
theorem proposition8_proof (h : StableDomain μ α B) {δ : ℝ} (hδ : 0 < δ)
    (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ, 1 ≤ n →
      (stepsLaw μ).real {ω | ∃ i ≤ n, (walk ω i : ℝ) ≤ -(u * B n)} ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, H⟩ := Scalar.exists_walkMinimum_tail_bounds h hδ hδα
  refine ⟨C₁, C₂, hC₁, hC₂, fun u hu n hn => ?_⟩
  let E : Set (ℕ → ℕ) := {ω | ∃ i ≤ n, (walk ω i : ℝ) ≤ -(u * B n)}
  let A : Set (Fin n → ℤ) :=
    {v | ∃ i ≤ n, ((((List.ofFn v).take i).sum : ℤ) : ℝ) ≤ -(u * B n)}
  have hE : E = (steps n) ⁻¹' A := by
    ext ω
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, by rwa [walk_eq_sum_take ω hi] at h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, by rwa [walk_eq_sum_take ω hi]⟩
  change (stepsLaw μ).real E ≤ _
  rw [measureReal_def, hE, ← Measure.map_apply (measurable_steps n)
    (Set.to_countable _).measurableSet, stepsLaw_map_steps, ← measureReal_def]
  exact H n u hn hu

end StableBGWTailBounds
