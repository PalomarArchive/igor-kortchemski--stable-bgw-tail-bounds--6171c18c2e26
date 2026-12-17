/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.SurvivingTransfer
import BGW.StableTrees.Survival

/-!
# Proof of Lemma 21

The limit `B_n P_μ(Z_{n/B_n} > 0) → (α - 1)^{-1/(α - 1)}`, for both integer parts of `n / B_n`.
-/

public section

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.StableTrees.Survival
open scoped Topology

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

theorem lemma21_proof (h : StableDomain μ α B) :
    Tendsto (fun n : ℕ => B n * (bgwLaw μ).real {t | 0 < t.generationSize ⌊n / B n⌋₊}) atTop
        (𝓝 ((α - 1) ^ (-1 / (α - 1)))) ∧
      Tendsto (fun n : ℕ => B n * (bgwLaw μ).real {t | 0 < t.generationSize ⌈n / B n⌉₊}) atTop
        (𝓝 ((α - 1) ^ (-1 / (α - 1)))) := by
  have hs (k : ℕ) := bgwLaw_generation_pos h.critical h.nondegenerate k
  simp only [hs]
  have hv : (α - 1) ^ (-1 / (α - 1)) = csbpSurvival α 1 := by rw [csbpSurvival, mul_one]
  rw [hv]
  have hfloor := tendsto_floor_scale h (δ := 1) zero_lt_one
  simp only [one_mul] at hfloor
  refine ⟨tendsto_survivalProb_scaled h zero_lt_one hfloor,
    tendsto_survivalProb_scaled h zero_lt_one ?_⟩
  have hup : Tendsto (fun n : ℕ => (⌊(n : ℝ) / B n⌋₊ : ℝ) * B n / n + B n / n) atTop (𝓝 1) := by
    simpa using hfloor.add (tendsto_B_div_n h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfloor hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hB := h.pos n hn
    gcongr
    exact Nat.floor_le_ceil _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hB := h.pos n hn
    rw [← add_div, ← add_one_mul]
    gcongr
    exact_mod_cast Nat.ceil_le_floor_add_one _

end StableBGWTailBounds
