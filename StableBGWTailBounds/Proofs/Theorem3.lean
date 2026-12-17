/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.TreeTransfer
import BGW.StableTrees.Scalar.ConditionedSupremumTail

/-!
# Proof of Theorem 3

Tail bound `P(Δ(t_n) ≥ u B_n) ≤ C₁ exp(-C₂ u^δ)` for the maximum outdegree of a size-conditioned
tree, transferred from the library's scalar estimate.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

theorem theorem3_proof (h : StableDomain μ α B) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | u * B n ≤ (t.maxDegree : ℝ)} ≤ C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨C₁, C₂, h₁, h₂, H⟩ := Scalar.exists_exactSizeMaxDegree_tail_bounds h hδ hδα
  refine ⟨C₁, C₂, h₁, h₂, fun u hu n hn => ?_⟩
  rw [condTreeLaw_real]
  exact H n u ((admissible_iff μ n).mp hn) hu

end StableBGWTailBounds
