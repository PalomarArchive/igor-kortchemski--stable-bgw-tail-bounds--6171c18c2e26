/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.SurvivingTransfer
import BGW.Spine.SurvivedGenerationTail
import BGW.LocallyFinite.GenerationLaw

/-!
# Proof of Proposition 6

Small values of the generations of the surviving tree, transferred from the library's small-ball
estimate for survived generations.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.StableTrees.Survival

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

theorem proposition6_proof (h : StableDomain μ α B) {β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      (survivingTreeLaw μ h.critical).real {T | heightTail μ n * survivingGeneration T n ≤ x} ≤
        C * x ^ β := by
  obtain ⟨C, hC, H⟩ := Spine.exists_survivedGeneration_smallBall h
    (offspringMean_ne_zero h.critical) (offspringMean_ne_top h.critical) hβ hβα
  refine ⟨C, hC, fun n hn x hx => ?_⟩
  have hb := H n hn x hx
  have hm : MeasurableSet {T | Spine.survivedGeneration μ n T ≤ x} := by
    have hg := LocallyFinite.measurable_generationSize n
    have hf : Measurable (Spine.survivedGeneration μ n) := by
      unfold Spine.survivedGeneration
      exact (measurable_of_countable fun k : ℕ => (k : ℝ)).comp hg |>.const_mul _
    exact measurableSet_le hf measurable_const
  rw [← survivingTreeLaw_map_fst h.critical, measureReal_def,
    Measure.map_apply measurable_fst hm] at hb
  rw [measureReal_def, heightTail_eq h.critical h.nondegenerate]
  exact hb

end StableBGWTailBounds
