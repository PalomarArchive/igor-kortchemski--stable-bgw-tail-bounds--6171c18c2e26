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
# Proof of Theorem 5

A nonempty generation of a size-conditioned tree is unlikely to be small:
`P(0 < Z < v B_n) ≤ C₁ v^γ`, transferred from the library's spine estimate.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

theorem theorem5_proof (h : StableDomain μ α B) {γ η : ℝ} (hγ : 0 < γ) (hγα : γ < α - 1)
    (hη : 0 < η) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : ℝ, η ≤ u → ∀ v : ℝ, 0 ≤ v → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | 0 < t.generationSize (level B n u) ∧
        (t.generationSize (level B n u) : ℝ) < v * B n} ≤ C₁ * v ^ γ := by
  obtain ⟨C₁, h₁, H⟩ := Spine.exists_exactSizeGeneration_lowerTail h hγ hγα hη
  refine ⟨C₁, h₁, fun u hu v hv n hn => ?_⟩
  rw [condTreeLaw_real]
  exact H u hu v hv n ((admissible_iff μ n).mp hn)

end StableBGWTailBounds
