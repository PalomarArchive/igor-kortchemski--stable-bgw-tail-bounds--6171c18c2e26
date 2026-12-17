/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs
import StableBGWTailBounds.Proofs.Theorem12
import StableBGWTailBounds.Proofs.StableDensityPos
import StableBGWTailBounds.Proofs.StableDensityNeg
import StableBGWTailBounds.Proofs.BridgeLaplace

/-!
# Proof of Corollary 13

Theorem 12, the two asymptotics of the stable density and the Laplace estimate of the integral.
-/

public section

open MeasureTheory Filter BGW BGW.StableTrees BGW.StableTrees.Scalar

namespace StableBGWTailBounds

variable {α : ℝ}

/-- Corollary 13 (`cor:Xbr`): the tail of the supremum of the bridge, for `1 < α < 2`. -/
theorem corollary13_proof (hα : 1 < α) (hα2 : α < 2) :
    Asymptotics.IsEquivalent atTop (bridgeSupTail α) (bridgeSupEquivalent α) := by
  have h12 := fun (u : ℝ) (hu : 0 < u) => theorem12_proof (α := α) ⟨hα, hα2.le⟩ hu
  refine (bridgeSup_isEquivalent_of hα hα2 (gamma_neg_pos_of_one_lt_lt_two hα hα2)
    (tendsto_stableDensity_pos_scaled hα hα2) (stableDensity_neg_isEquivalent hα hα2)
    fun u hu => (h12 u hu).1).congr_left ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  exact (h12 u hu).2.symm

end StableBGWTailBounds
