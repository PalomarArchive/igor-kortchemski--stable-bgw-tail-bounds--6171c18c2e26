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
# Proof of Theorem 1

Tail bound `P(W(t_n) ≥ u B_n) ≤ C₁ exp(-C₂ u^γ)` for the width of a size-conditioned tree,
transferred from the library's scalar estimate.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

theorem theorem1_proof (h : StableDomain μ α B) {γ : ℝ} (hγ : 0 < γ) (hγα : γ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | u * B n ≤ (t.treeWidth : ℝ)} ≤ C₁ * Real.exp (-C₂ * u ^ γ) := by
  obtain ⟨C₁, C₂, h₁, h₂, H⟩ := Scalar.exists_exactSizeWidth_tail_bounds h hγ hγα
  refine ⟨C₁, C₂, h₁, h₂, fun u hu n hn => ?_⟩
  rw [condTreeLaw_real]
  exact H n u ((admissible_iff μ n).mp hn) hu

end StableBGWTailBounds
