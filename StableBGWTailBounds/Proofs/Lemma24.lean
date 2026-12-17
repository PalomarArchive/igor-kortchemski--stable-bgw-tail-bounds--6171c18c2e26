/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Proofs.SizeScale
import StableBGWTailBounds.Proofs.SurvivingTransfer
import BGW.Spine.OffSpineMoments

/-!
# Proof of Lemma 24

Transfer of the off-spine small-ball estimate from the inverse normalizer to the size scale.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite Filter Set
open BGW.Spine
open scoped ENNReal Topology

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

private theorem survivingBranchCount_measureReal (h : StableDomain μ α B) (g : ℕ) (r : ℝ) :
    (survivingTreeLaw μ h.critical).real
        {T | (survivingBranchCount T g : ℝ) ≤ r} =
      (spineBranchingLaw μ h.critical g).real {k : ℕ | (k : ℝ) ≤ r} := by
  rw [measureReal_def, measureReal_def, ← survivingTreeLaw_map_branchCount h.critical g,
    Measure.map_apply (measurable_survivingBranchCount g) ((Set.to_countable _).measurableSet)]
  rfl

/-- Lemma 24 (`lem:inflame`): small values of the branching count of the spine. -/
theorem lemma24_proof (h : StableDomain μ α B) {δ : ℝ} (hδ : 1 < δ) (hδα : δ < α) {c₀ C₀ α₁ : ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hα₁ : α < α₁) :
    ∃ γ C₁ C₂ : ℝ, 0 < γ ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∀ (u t : ℝ) (n g : ℕ), 1 ≤ n → 2 ≤ u → u ≤ B n →
      2 * g * B n = u * n → c₀ * u * n / B n ≤ u ^ (δ - 1) * B n → 1 ≤ t →
      t ≤ sizeScale μ α (u ^ (δ - 1) * B n) / sizeScale μ α (c₀ * u * n / B n) →
      (survivingTreeLaw μ h.critical).real
          {T | (survivingBranchCount T g : ℝ) ≤ C₀ * (u ^ (δ - 1) * B n / t ^ (1 / α₁))} ≤
        C₁ * Real.exp (-C₂ * u ^ δ * t ^ γ) := by
  obtain ⟨γ, A₁, A₂, hγ, hA₁, hA₂, hlib⟩ :=
    Spine.exists_offSpineCount_smallBall_bound h hδ hδα hc₀ hC₀ hα₁
  obtain ⟨c, C, hc, hC, hcomp⟩ := exists_sizeScale_comparable_inverseNorming h
  obtain ⟨D, hD, hDcomp⟩ := exists_inv_sizeScale_le_inverseNorming h
  let K := max 1 (C * D)
  have hCD : 0 < C * D := mul_pos hC hD
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hCDK : C * D ≤ K := le_max_right _ _
  let C₂ := A₂ / K ^ γ
  have hC₂ : 0 < C₂ := div_pos hA₂ (Real.rpow_pos_of_pos hK γ)
  refine ⟨γ, A₁, C₂, hγ, hA₁, hC₂, fun u t n g hn hu huB hg hXY ht htr => ?_⟩
  let X := u ^ (δ - 1) * B n
  let Y := c₀ * u * n / B n
  let I := fun z : ℝ => (Scalar.inverseNorming B z : ℝ)
  have hIY : 0 < I Y := by
    dsimp [I]
    exact_mod_cast Scalar.one_le_inverseNorming B Y
  have hratio : t ≤ K * (I X / I Y) := by
    have hSX := (hcomp X).2
    have hDY := hDcomp Y
    have hSY : 0 < sizeScale μ α Y := sizeScale_pos h Y
    have hIX : 0 < I X := by
      dsimp [I]
      exact_mod_cast Scalar.one_le_inverseNorming B X
    have hscale : sizeScale μ α X / sizeScale μ α Y ≤ (C * D) * (I X / I Y) := by
      calc
        sizeScale μ α X / sizeScale μ α Y = sizeScale μ α X * (1 / sizeScale μ α Y) := by
          rw [one_div, ← div_eq_mul_inv]
        _ ≤ (C * I X) * (D * (1 / I Y)) := by
          apply mul_le_mul hSX hDY (by positivity) (by positivity)
        _ = (C * D) * (I X / I Y) := by
          dsimp [I]
          field_simp
    calc
      t ≤ sizeScale μ α X / sizeScale μ α Y := htr
      _ ≤ (C * D) * (I X / I Y) := hscale
      _ ≤ K * (I X / I Y) := by
        apply mul_le_mul_of_nonneg_right hCDK
        exact div_nonneg hIX.le hIY.le
  have hIratio : 1 ≤ I X / I Y := by
    rw [le_div_iff₀ hIY]
    have hmono : Scalar.inverseNorming B Y ≤ Scalar.inverseNorming B X :=
      Scalar.inverseNorming_le (Scalar.one_le_inverseNorming B _)
        (hXY.trans (Scalar.le_norming_inverseNorming_of_stableDomain h _))
    simp only [one_mul]
    dsimp only [I]
    exact_mod_cast hmono
  have hX0 : 0 ≤ X := by
    dsimp [X]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (h.pos n hn).le
  have huδ : 0 < u ^ δ := Real.rpow_pos_of_pos (by linarith) _
  have hα₁0 : 0 ≤ 1 / α₁ := by
    have hpos : 0 < α₁ := by linarith [h.alpha_mem.1]
    exact one_div_nonneg.mpr hpos.le
  rw [survivingBranchCount_measureReal h g
    (C₀ * (u ^ (δ - 1) * B n / t ^ (1 / α₁)))]
  have hmonoEvent {s : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
      {k : ℕ | (k : ℝ) ≤ C₀ * (X / t ^ (1 / α₁))} ⊆
        {k : ℕ | (k : ℝ) ≤ C₀ * X / s ^ (1 / α₁)} := by
    intro k hk
    have hpow : s ^ (1 / α₁) ≤ t ^ (1 / α₁) := Real.rpow_le_rpow (by positivity) hst hα₁0
    have hsp : 0 < s ^ (1 / α₁) := Real.rpow_pos_of_pos (by positivity) _
    have hcap : C₀ * (X / t ^ (1 / α₁)) ≤ C₀ * X / s ^ (1 / α₁) := by
      have hd : X / t ^ (1 / α₁) ≤ X / s ^ (1 / α₁) := by
        exact div_le_div_of_nonneg_left hX0 hsp hpow
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hd hC₀.le
    exact hk.trans hcap
  by_cases htK : K ≤ t
  · let s := t / K
    have hs : 1 ≤ s := (le_div_iff₀ hK).mpr (by simpa using htK)
    have hst : s ≤ t := by
      apply (div_le_iff₀ hK).mpr
      nlinarith [mul_le_mul_of_nonneg_right hK1 (show 0 ≤ t by linarith)]
    have hsr : s ≤ I X / I Y := by
      have hh := div_le_div_of_nonneg_right hratio hK.le
      calc
        t / K ≤ K * (I X / I Y) / K := hh
        _ = I X / I Y := by field_simp
    have hb : (spineBranchingLaw μ h.critical g).real
        {k | (k : ℝ) ≤ C₀ * X / s ^ (1 / α₁)} ≤
          A₁ * Real.exp (-A₂ * u ^ δ * s ^ γ) := by
      simpa only [X, Y, mul_assoc] using hlib n g u s hn hu huB hg hXY hs hsr
    have hm := measureReal_mono (μ := spineBranchingLaw μ h.critical g)
      (hmonoEvent hs hst) (measure_ne_top _ _)
    apply hm.trans hb |>.trans
    apply mul_le_mul_of_nonneg_left _ hA₁.le
    apply Real.exp_le_exp.mpr
    have hpow : s ^ γ = t ^ γ / K ^ γ := by
      dsimp [s]
      exact Real.div_rpow (by positivity) (by positivity) γ
    dsimp [C₂]
    rw [hpow]
    have hKγ : 0 < K ^ γ := Real.rpow_pos_of_pos hK γ
    field_simp
    norm_num
  · have htK' : t ≤ K := le_of_not_ge htK
    have hb : (spineBranchingLaw μ h.critical g).real
        {k | (k : ℝ) ≤ C₀ * X / (1 : ℝ) ^ (1 / α₁)} ≤
          A₁ * Real.exp (-A₂ * u ^ δ * (1 : ℝ) ^ γ) := by
      simpa only [X, Y, mul_assoc] using hlib n g u 1 hn hu huB hg hXY le_rfl hIratio
    have hm := measureReal_mono (μ := spineBranchingLaw μ h.critical g)
      (hmonoEvent le_rfl ht) (measure_ne_top _ _)
    apply hm.trans hb |>.trans
    apply mul_le_mul_of_nonneg_left _ hA₁.le
    apply Real.exp_le_exp.mpr
    have htγ : t ^ γ ≤ K ^ γ := Real.rpow_le_rpow (by positivity) htK' hγ.le
    have hC₂t : C₂ * u ^ δ * t ^ γ ≤ A₂ * u ^ δ := by
      dsimp [C₂]
      have hKγ : 0 < K ^ γ := Real.rpow_pos_of_pos hK γ
      have hprod : (t ^ γ) / (K ^ γ) ≤ 1 := (div_le_one hKγ).mpr htγ
      have huδ0 := huδ.le
      field_simp
      nlinarith [mul_nonneg huδ0 (sub_nonneg.mpr hprod)]
    simp only [Real.one_rpow, mul_one]
    linarith

end StableBGWTailBounds
