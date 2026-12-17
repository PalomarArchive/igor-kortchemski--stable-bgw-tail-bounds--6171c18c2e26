/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.TreeTransfer
import BGW.Spine.GenerationTail

/-!
# Proof of Corollary 7

Large values (part (i)) and small positive values (part (ii)) of a generation of a size-conditioned
tree, transferred from the library's spine estimates.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

theorem corollary7_i_proof (h : StableDomain μ α B) {γ δ : ℝ} (hγ : 0 < γ) (hγα : γ < α / (α - 1))
    (hδ : 0 < δ) (hδα : δ < α) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ v : ℝ, 0 ≤ v → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | v * B n < (t.generationSize (level B n u) : ℝ)} ≤
        C₁ * Real.exp (-C₂ * (u ^ δ + v ^ γ)) := by
  obtain ⟨C₁, C₂, h₁, h₂, H⟩ := Spine.exists_exactSizeGeneration_upperTail h hγ hγα hδ hδα
  refine ⟨C₁, C₂, h₁, h₂, fun u hu v hv n hn => ?_⟩
  rw [condTreeLaw_real]
  exact H u hu v hv n ((admissible_iff μ n).mp hn)

theorem corollary7_ii_proof (h : StableDomain μ α B) {γ δ η : ℝ} (hγ : 0 < γ)
    (hγα : γ < (α - 1) / 2) (hδ : 0 < δ) (hδα : δ < α) (hη : 0 < η) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, η ≤ u → ∀ v : ℝ, 0 ≤ v → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | 0 < t.generationSize (level B n u) ∧
        (t.generationSize (level B n u) : ℝ) < v * B n} ≤ C₁ * v ^ γ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨C₁, C₂, h₁, h₂, H⟩ := Spine.exists_exactSizeGeneration_jointTail h hγ hγα hδ hδα hη
  refine ⟨C₁, C₂, h₁, h₂, fun u hu v hv n hn => ?_⟩
  rw [condTreeLaw_real]
  exact H u hu v hv n ((admissible_iff μ n).mp hn)

end StableBGWTailBounds
