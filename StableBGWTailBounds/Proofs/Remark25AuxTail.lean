/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Proofs.Remark25AuxLimit

/-!
# Lower tails for Remark 25

Power-law lower-tail bounds for the limiting survived-generation law.
-/

public section

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.StableTrees.Survival
open BGW.LocallyFinite
open scoped ENNReal Topology

namespace StableBGWTailBounds.Remark25

/-- Every power strictly above `r` gives a positive lower-tail bound near zero. -/
theorem exists_eventual_measureReal_Iic_lower {r ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hneg : ν (Set.Iio 0) = 0)
    (hL : ∀ lam : ℝ, 0 ≤ lam →
      (∫ z, Real.exp (-lam * z) ∂ν) = limitTransform r lam)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
      C * x ^ (r + ε) ≤ ν.real (Set.Iic x) := by
  let δ := ε / 2
  let η := δ / r
  let q := 1 + η
  let c := (1 / r) / 2
  let s := (r + δ) / η
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hlam : Tendsto (fun x : ℝ => x ^ (-q)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by dsimp [q]; linarith)
  have hLx' : Tendsto (fun x : ℝ => x ^ (-η)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hη)
  have hlow := hlam.eventually (eventually_limitTransform_lower hr hr1)
  have hexp := hLx'.eventually (eventually_exp_neg_le_mul_rpow (half_pos hc) s)
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [hlow, hexp, Ioo_mem_nhdsGT zero_lt_one] with x hlow hexp hx
  have hlamLower : c * x ^ (r + δ) = c * (x ^ (-q)) ^ (-r) := by
    congr 1
    rw [← Real.rpow_mul hx.1.le]
    congr 1
    dsimp [q, η, δ]
    field_simp
  have hpowL : (x ^ (-η)) ^ (-s) = x ^ (r + δ) := by
    rw [← Real.rpow_mul hx.1.le]
    congr 1
    dsimp [s, η]
    field_simp
  have hupper := limitTransform_le_measureReal_Iic hneg hL
    (lam := x ^ (-q)) (x := x) (Real.rpow_pos_of_pos hx.1 _) hx.1.le
  dsimp [c] at hlamLower
  dsimp [c] at hc ⊢
  have hexp' : Real.exp (-(x ^ (-q) * x)) ≤
      (((1 / r) / 2) / 2) * x ^ (r + δ) := by
    have hLarg : x ^ (-q) * x = x ^ (-η) := by
      rw [← Real.rpow_add_one hx.1.ne']
      congr 1
      dsimp [q, η]
      ring
    rw [hLarg]
    rw [hpowL] at hexp
    exact hexp
  rw [← hlamLower] at hlow
  simp only [neg_mul] at hupper hexp'
  have hpow : x ^ (r + ε) ≤ x ^ (r + δ) :=
    Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by dsimp [δ]; linarith)
  have hmul : (c / 2) * x ^ (r + ε) ≤ (c / 2) * x ^ (r + δ) :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  exact hmul.trans (by dsimp [c] at hmul ⊢; linarith)

/-- The near-zero lower-tail bound extends to every point of `[0,1]`. -/
theorem exists_measureReal_Iic_lower {r ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hneg : ν (Set.Iio 0) = 0)
    (hL : ∀ lam : ℝ, 0 ≤ lam →
      (∫ z, Real.exp (-lam * z) ∂ν) = limitTransform r lam)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      C * x ^ (r + ε) ≤ ν.real (Set.Iic x) := by
  obtain ⟨c, hc, hev⟩ := exists_eventual_measureReal_Iic_lower hr hr1 hneg hL hε
  obtain ⟨δ₀, hδ₀, hbound⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let δ := min (δ₀ / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hδ₀) zero_lt_one
  have hδlt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hdistδ : dist δ 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact hδlt
  have hboundδ := hbound (Metric.mem_ball.mpr hdistδ) hδ
  refine ⟨c * δ ^ (r + ε), mul_pos hc (Real.rpow_pos_of_pos hδ _), fun x hx hx1 => ?_⟩
  have hδpow : δ ^ (r + ε) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hCle : c * δ ^ (r + ε) ≤ c := by
    have hp : 0 ≤ δ ^ (r + ε) := Real.rpow_nonneg hδ.le _
    nlinarith
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.zero_rpow (by positivity : r + ε ≠ 0), mul_zero]
    exact measureReal_nonneg
  by_cases hxδ : x < δ
  · have hdist : dist x 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx]
      exact hxδ.trans hδlt
    have hb := hbound (Metric.mem_ball.mpr hdist) hx
    exact (mul_le_mul_of_nonneg_right hCle (Real.rpow_nonneg hx.le _)).trans hb
  · have hδx : δ ≤ x := le_of_not_gt hxδ
    have hxp : x ^ (r + ε) ≤ 1 := Real.rpow_le_one hx.le hx1 (by positivity)
    have hC : c * δ ^ (r + ε) * x ^ (r + ε) ≤ c * δ ^ (r + ε) := by
      have hp : 0 ≤ x ^ (r + ε) := Real.rpow_nonneg hx.le _
      nlinarith [mul_pos hc (Real.rpow_pos_of_pos hδ (r + ε))]
    exact hC.trans (hboundδ.trans (measureReal_mono (Set.Iic_subset_Iic.mpr hδx)
      (measure_ne_top _ _)))

end StableBGWTailBounds.Remark25
