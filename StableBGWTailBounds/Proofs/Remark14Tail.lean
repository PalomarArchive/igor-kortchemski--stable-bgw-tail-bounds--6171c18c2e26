/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs
public import StableBGWTailBounds.Proofs.Remark14Optimal
import StableBGWTailBounds.Proofs.Theorem12
import StableBGWTailBounds.Proofs.Corollary13
import StableBGWTailBounds.Proofs.Remark14

/-!
# Remark 14: tail of the excursion at a uniform time

The excursion at an independent uniform time has the law of the supremum of the bridge, so Theorem
12 and Corollary 13 apply to it. The optimality of the exponent of Theorem 9 is in
`Remark14Optimal`.
-/

public section

open MeasureTheory Filter BGW BGW.StableTrees BGW.StableTrees.Scalar BGW.Skorokhod
open scoped unitInterval

namespace StableBGWTailBounds

variable {α : ℝ}

/-- The excursion at an independent uniform time has the tail of the supremum of the bridge. -/
theorem uniformPoint_tail_eq_bridgeSupTail (hα : 1 < α ∧ α ≤ 2) (u : ℝ) :
    ((levyExcLaw α : Measure (D 1 ℝ)).prod (volume : Measure I)).real {p | u ≤ p.1 p.2} =
      bridgeSupTail α u := by
  have hmap := remark14_uniformPoint_proof hα
  have hm : MeasurableSet (Set.Ici u) := measurableSet_Ici
  calc
    _ = (((levyExcLaw α : Measure (D 1 ℝ)).prod (volume : Measure I)).map
          (fun p => p.1 p.2)).real (Set.Ici u) := (map_measureReal_apply measurable_eval₂ hm).symm
    _ = ((stableBridgeLaw α : Measure (D 1 ℝ)).map (fun f => ⨆ s, f s)).real (Set.Ici u) := by
      rw [hmap]
    _ = bridgeSupTail α u :=
      map_measureReal_apply (lipschitzWith_one_iSup zero_le_one).continuous.measurable hm

/-- Remark 14 (`rem:rayleigh`): Theorem 12 and Corollary 13 hold with `X^exc_U` in place of the
supremum of the bridge. -/
theorem remark14_tail_proof (hα : 1 < α ∧ α ≤ 2) :
    (∀ u : ℝ, 0 < u →
      ((levyExcLaw α : Measure (D 1 ℝ)).prod (volume : Measure I)).real {p | u ≤ p.1 p.2} =
        |Real.Gamma (-1 / α)| * u * ∫ s in (0 : ℝ)..1, bridgeSupIntegrand α u s) ∧
      (α < 2 → Asymptotics.IsEquivalent atTop
        (fun u =>
          ((levyExcLaw α : Measure (D 1 ℝ)).prod (volume : Measure I)).real {p | u ≤ p.1 p.2})
        (bridgeSupEquivalent α)) := by
  simp only [uniformPoint_tail_eq_bridgeSupTail hα]
  exact ⟨fun u hu => (theorem12_proof hα hu).2, fun h2 => corollary13_proof hα.1 h2⟩

end StableBGWTailBounds
