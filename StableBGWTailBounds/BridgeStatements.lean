/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs
public import BGW.StableTrees.BrownianExcursion
public import BGW.StableTrees.ExcursionLocalTransfer
public import BGW.Skorokhod.Jump
public import BGW.ContinuumTrees.StandardBrownianExcursion
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import StableBGWTailBounds.Proofs.Theorem12
import StableBGWTailBounds.Proofs.Corollary13
import StableBGWTailBounds.Proofs.Remark14
import StableBGWTailBounds.Proofs.Remark14Tail
import StableBGWTailBounds.Proofs.Proposition18

/-!
# Statements on the stable bridge and the stable excursion

The results of the paper on the bridge `X^br` (law `stableBridgeLaw α`) and the normalized excursion
`X^exc` (law `levyExcLaw α`) of the spectrally positive strictly stable Lévy process whose value at
time `1` is `Y_α`. Both are laws on the space `D 1 ℝ` of càdlàg functions on `[0, 1]`. The density
of `Y_α` is `stableDensity α`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.StableTrees.Scalar
open BGW.Skorokhod
open scoped Topology ENNReal unitInterval

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

/-! ## The supremum of the bridge -/

/-- Theorem 12 (`thm:Xbr`): the law of the supremum of the bridge, with a convergent integral. -/
theorem theorem12 (hα : 1 < α ∧ α ≤ 2) {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable (bridgeSupIntegrand α u) volume 0 1 ∧
      bridgeSupTail α u =
        |Real.Gamma (-1 / α)| * u * ∫ s in (0 : ℝ)..1, bridgeSupIntegrand α u s := by
  exact theorem12_proof hα hu

/-- Corollary 13 (`cor:Xbr`): the tail of the supremum of the bridge, for `1 < α < 2`. -/
theorem corollary13 (hα : 1 < α) (hα2 : α < 2) :
    Asymptotics.IsEquivalent atTop (bridgeSupTail α) (bridgeSupEquivalent α) := by
  exact corollary13_proof hα hα2

/-! ## Remark 14

For a path `f` with `f 0 = f 1 = 0`, such as a bridge, `excursionCyclicShift s f` is the path
`f^{(s)}` of the paper: `f (s + t) - f s` for `t ≤ 1 - s`, and `f (s + t - 1) - f s` after. -/

/-- Remark 14 (`rem:rayleigh`): the bridge shifted at a fixed time has the law of the bridge. -/
theorem remark14_shift (hα : 1 < α ∧ α ≤ 2) (s : I) :
    (stableBridgeLaw α : Measure (D 1 ℝ)).map (excursionCyclicShift s) =
      (stableBridgeLaw α : Measure (D 1 ℝ)) := by
  exact remark14_shift_proof hα s

/-- Remark 14 (`rem:rayleigh`): the bridge shifted at `T^*` has the law of the excursion. -/
theorem remark14_vervaat (hα : 1 < α ∧ α ≤ 2) :
    (stableBridgeLaw α : Measure (D 1 ℝ)).map (fun f => excursionCyclicShift (argminTime f) f) =
      (levyExcLaw α : Measure (D 1 ℝ)) := by
  exact remark14_vervaat_proof hα

/-- Remark 14 (`rem:rayleigh`): for `U` uniform and independent of the bridge, `[T^* + U]` is
uniform and independent of the bridge. -/
theorem remark14_uniform (hα : 1 < α ∧ α ≤ 2) :
    ((stableBridgeLaw α : Measure (D 1 ℝ)).prod (volume : Measure I)).map
        (fun p => (p.1, addMod (argminTime p.1) p.2)) =
      (stableBridgeLaw α : Measure (D 1 ℝ)).prod (volume : Measure I) := by
  exact remark14_uniform_proof hα

/-- Remark 14 (`rem:rayleigh`): the excursion at an independent uniform time has the law of the
supremum of the bridge. -/
theorem remark14_uniformPoint (hα : 1 < α ∧ α ≤ 2) :
    ((levyExcLaw α : Measure (D 1 ℝ)).prod (volume : Measure I)).map (fun p => p.1 p.2) =
      (stableBridgeLaw α : Measure (D 1 ℝ)).map (fun f => ⨆ s, f s) := by
  exact remark14_uniformPoint_proof hα

/-- Remark 14 (`rem:rayleigh`): Theorem 12 and Corollary 13 hold with `X^exc_U` in place of the
supremum of the bridge. -/
theorem remark14_tail (hα : 1 < α ∧ α ≤ 2) :
    (∀ u : ℝ, 0 < u →
      ((levyExcLaw α : Measure (D 1 ℝ)).prod (volume : Measure I)).real {p | u ≤ p.1 p.2} =
        |Real.Gamma (-1 / α)| * u * ∫ s in (0 : ℝ)..1, bridgeSupIntegrand α u s) ∧
      (α < 2 → Asymptotics.IsEquivalent atTop
        (fun u =>
          ((levyExcLaw α : Measure (D 1 ℝ)).prod (volume : Measure I)).real {p | u ≤ p.1 p.2})
        (bridgeSupEquivalent α)) := by
  exact remark14_tail_proof hα

/-- Remark 14 (`rem:rayleigh`), case `α = 2`: the excursion is `√2` times the normalized Brownian
excursion `e`, `2 e_U` has the Rayleigh law, and `X^exc_U` and the supremum of the bridge have
tail `exp(-u²)`. -/
theorem remark14_brownian :
    (levyExcLaw 2 : Measure (D 1 ℝ)) =
        (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(I, ℝ)).map
          (fun e => ofContinuous (T := 1) (Real.sqrt 2 • e)) ∧
      (∀ x : ℝ, 0 ≤ x →
        ((BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(I, ℝ)).prod
          (volume : Measure I)).real {p | x ≤ 2 * p.1 p.2} = Real.exp (-x ^ 2 / 2)) ∧
      ∀ u : ℝ, 0 ≤ u →
        ((levyExcLaw 2 : Measure (D 1 ℝ)).prod (volume : Measure I)).real {p | u ≤ p.1 p.2} =
            Real.exp (-u ^ 2) ∧
          bridgeSupTail 2 u = Real.exp (-u ^ 2) := by
  exact remark14_brownian_proof

/-- Remark 14 (`rem:rayleigh`): the supremum of the bridge is stochastically smaller than the
supremum of the excursion. -/
theorem remark14_le (hα : 1 < α ∧ α ≤ 2) {u : ℝ} (hu : 0 ≤ u) :
    bridgeSupTail α u ≤ (levyExcLaw α : Measure (D 1 ℝ)).real {f | u ≤ ⨆ s, f s} := by
  exact remark14_le_proof hα hu

/-- Remark 14 (`rem:rayleigh`): the exponent `α / (α - 1)` is optimal in Theorem 9. -/
theorem remark14_optimal (h : StableDomain μ α B) {δ : ℝ} (hδ : α / (α - 1) < δ) :
    ¬ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ,
      stepsLaw μ {ω | hittingTime 1 ω = n} ≠ 0 →
      ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).real
          {ω | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ (walk ω i : ℝ)} ≤ C₁ * Real.exp (-C₂ * u ^ δ) := by
  exact remark14_optimal_proof h hδ

/-! ## Moments of the maximum outdegree -/

/-- Proposition 18: for `1 < α < 2` and `p ≥ 1`, the `p`-th moment of `Δ(t_n) / B_n` converges to
the `p`-th moment of the maximal jump of the excursion, which is finite. -/
theorem proposition18 (h : StableDomain μ α B) (hα2 : α < 2) (hap : Aperiodic μ) {p : ℝ}
    (hp : 1 ≤ p) :
    Integrable (fun f => maxJump f ^ p) (levyExcLaw α : Measure (D 1 ℝ)) ∧
      Tendsto (fun n => ∫ t, (t.maxDegree : ℝ) ^ p / B n ^ p ∂condTreeLaw μ n) atTop
        (𝓝 (∫ f, maxJump f ^ p ∂(levyExcLaw α : Measure (D 1 ℝ)))) := by
  exact proposition18_proof h hα2 hap hp

end StableBGWTailBounds
