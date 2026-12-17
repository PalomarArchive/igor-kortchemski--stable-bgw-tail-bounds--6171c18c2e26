/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
public import BGW.StableTrees.BrownianExcursion
public import BGW.StableTrees.ExcursionLocalTransfer
public import BGW.Skorokhod.Jump
public import BGW.ContinuumTrees.StandardBrownianExcursion
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Definitions on the stable bridge and the stable excursion

The two sides of Theorem 12 and Corollary 13, the time `T^*` of the infimum of a path, and addition
modulo `1` on `[0, 1]`, for the statements on the bridge `X^br` and the excursion `X^exc`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.StableTrees.Scalar
open BGW.Skorokhod
open scoped Topology ENNReal unitInterval

namespace StableBGWTailBounds

/-- `P(sup X^br ≥ u)`. -/
noncomputable def bridgeSupTail (α u : ℝ) : ℝ :=
  (stableBridgeLaw α : Measure (D 1 ℝ)).real {f | u ≤ ⨆ s, f s}

/-- The integrand of Theorem 12. -/
noncomputable def bridgeSupIntegrand (α u s : ℝ) : ℝ :=
  1 / (s ^ (1 / α) * (1 - s) ^ (1 + 1 / α)) * stableDensity α (u / s ^ (1 / α)) *
    stableDensity α (-(u / (1 - s) ^ (1 / α)))

/-- The right-hand side of Corollary 13. -/
noncomputable def bridgeSupEquivalent (α u : ℝ) : ℝ :=
  |Real.Gamma (-1 / α)| / Real.Gamma (-α) *
    (α ^ ((4 * α - 1) / (2 * α - 2)) / Real.sqrt (2 * Real.pi * (α - 1))) *
    u ^ (-((2 + α) * (2 * α - 1) / (2 * (α - 1)))) *
    Real.exp (-((α - 1) * α ^ (-α / (α - 1)) * u ^ (α / (α - 1))))

/-- `T^* = inf {t ∈ [0, 1] : X_t = inf X}`. -/
noncomputable def argminTime (f : D 1 ℝ) : I :=
  Set.projIcc 0 1 zero_le_one (sInf {t : ℝ | ∃ h : t ∈ I, f ⟨t, h⟩ = ⨅ s, f s})

/-- The sum `[s + u]` of two times modulo `1`. -/
noncomputable def addMod (s u : I) : I :=
  Set.projIcc 0 1 zero_le_one (if (s : ℝ) + u ≤ 1 then (s : ℝ) + u else (s : ℝ) + u - 1)

end StableBGWTailBounds
