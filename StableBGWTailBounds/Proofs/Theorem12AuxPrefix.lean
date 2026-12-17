/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Proofs.Theorem12AuxPath
public import BGW.StableTrees.KendallAdapter
import BGW.StableTrees.StableBridgeClosed
import BGW.StableTrees.ExcursionMarkovKernel

/-!
# Passage-time density of bridge prefix minima for Theorem 12
-/

public section

open MeasureTheory ProbabilityTheory Filter Set BGW BGW.StableTrees BGW.StableTrees.Scalar
open BGW.Skorokhod
open scoped ENNReal NNReal

namespace StableBGWTailBounds.Theorem12

variable {α : ℝ}

/-- The transition density is jointly measurable in time and space. -/
theorem measurable_transitionDensity (hα : 1 < α ∧ α ≤ 2) :
    Measurable (fun z : ℝ × ℝ => stableDensityAt α z.1 z.2) := by
  unfold stableDensityAt
  exact (measurable_fst.pow_const _).mul
    ((continuous_stableDensity hα).measurable.comp
      ((measurable_fst.pow_const _).mul measurable_snd))

private theorem prefixWeight_eq_passage (hα : 1 < α ∧ α ≤ 2)
    {T x : ℝ≥0} (hT : 0 < T) (hT1 : (T : ℝ) < 1) :
    (stableBridgeLaw α : Measure (D 1 ℝ))
        {f | (⨅ t, restrict (E := ℝ) hT1.le f t) ≤ -(x : ℝ)} =
      ∫⁻ f in {f | firstPassageBelow x f < (T : WithTop ℝ≥0)},
        ENNReal.ofReal (stableDensityAt α (1 - T) (-f.1 T) / stableDensity α 0)
          ∂(stableLocalLaw α : Measure DLoc) := by
  let B : Set (D (T : ℝ) ℝ) := {g | (⨅ t, g t) ≤ -(x : ℝ)}
  have hB : MeasurableSet B :=
    measurableSet_le (lipschitzWith_one_iInf T.2).continuous.measurable measurable_const
  change (stableBridgeLaw α : Measure (D 1 ℝ)) (restrict hT1.le ⁻¹' B) = _
  rw [measure_restrict_preimage_stableBridgeLaw hα (NNReal.coe_pos.mpr hT) hT1 hB,
    ← map_restrict_stableLocalLaw hα hT]
  refine (setLIntegral_map (μ := (stableLocalLaw α : Measure DLoc)) hB
    (measurable_bridgePrefixWeight hα T.2).ennreal_ofReal
    (DLoc.measurable_restrict T)).trans ?_
  change (∫⁻ f in (DLoc.restrict T) ⁻¹' B,
    ENNReal.ofReal (stableDensityAt α (1 - T) (-f.1 T) / stableDensity α 0)
      ∂(stableLocalLaw α : Measure DLoc)) = _
  apply setLIntegral_congr
  filter_upwards [ae_prefix_iInf_le_iff_passage_lt (x := x) hα hT] with f hf
  exact propext hf

private theorem lintegral_transitionDensity (hα : 1 < α ∧ α ≤ 2)
    {r : ℝ≥0} (hr : 0 < r) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    (∫⁻ g, ENNReal.ofReal (stableDensityAt α b (z - g.1 r) / stableDensity α 0)
      ∂(stableLocalLaw α : Measure DLoc)) =
      ENNReal.ofReal (stableDensityAt α ((r : ℝ) + b) z / stableDensity α 0) := by
  have hr' := NNReal.coe_pos.mpr hr
  have hm : Measurable (fun y : ℝ => stableDensityAt α b (z - y)) :=
    (stableDensityAt_continuous hα).measurable.comp (measurable_const.sub measurable_id)
  have hd := stableDensity_zero_pos hα
  have hp : Integrable (fun y => stableDensityAt α (r : ℝ) y * stableDensityAt α b (z - y)) := by
    obtain ⟨C, hC⟩ := stableDensityAt_le_of_ge hα hb
    refine ((integrable_stableDensityAt hα hr').mul_const C).mono'
      (((stableDensityAt_continuous hα).measurable.mul hm).aestronglyMeasurable) ?_
    exact ae_of_all _ fun y => by
      have hy := stableDensityAt_nonneg hα hr' y
      have hy' := stableDensityAt_nonneg hα hb (z - y)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy hy')]
      exact mul_le_mul_of_nonneg_left (hC b le_rfl _) hy
  refine (lintegral_map (μ := (stableLocalLaw α : Measure DLoc))
    (hm.div_const (stableDensity α 0)).ennreal_ofReal (DLoc.measurable_eval r)).symm.trans ?_
  rw [map_eval_stableLocalLaw hα hr, stableLawAt_eq_withDensity hα hr',
    lintegral_withDensity_eq_lintegral_mul _
      (stableDensityAt_continuous hα).measurable.ennreal_ofReal (hm.div_const _).ennreal_ofReal]
  calc
    _ = ∫⁻ y : ℝ, ENNReal.ofReal
        ((stableDensityAt α (r : ℝ) y * stableDensityAt α b (z - y)) / stableDensity α 0) := by
      apply lintegral_congr
      intro y
      simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (stableDensityAt_nonneg hα hr' y),
        ← mul_div_assoc]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hp.div_const _)
        (ae_of_all _ fun y => div_nonneg
          (mul_nonneg (stableDensityAt_nonneg hα hr' y) (stableDensityAt_nonneg hα hb _)) hd.le),
        integral_div, integral_stableDensityAt_mul hα hr' hb]

private theorem prefixWeight_strongMarkov (hα : 1 < α ∧ α ≤ 2)
    {T x : ℝ≥0} (hT1 : (T : ℝ) < 1) :
    (∫⁻ f in {f | firstPassageBelow x f < (T : WithTop ℝ≥0)},
      ENNReal.ofReal (stableDensityAt α (1 - T) (-f.1 T) / stableDensity α 0)
        ∂(stableLocalLaw α : Measure DLoc)) =
    ∫⁻ f in {f | firstPassageBelow x f < (T : WithTop ℝ≥0)},
      ENNReal.ofReal (stableDensityAt α (1 - (passageTime x f : ℝ)) x / stableDensity α 0)
        ∂(stableLocalLaw α : Measure DLoc) := by
  let P : Measure DLoc := stableLocalLaw α
  let τ := firstPassageBelow x
  let A : Set DLoc := {f | τ f < (T : WithTop ℝ≥0)}
  have hτ := isStoppingTime_firstPassageBelow x
  have hA : MeasurableSet[hτ.measurableSpace] A := hτ.measurable measurableSet_Iio
  have hA₀ : MeasurableSet A := hτ.measurableSpace_le A hA
  have hZ : Measurable[hτ.measurableSpace] (passageTime x) := hτ.measurable.untopD 0
  let H : ℝ≥0 × DLoc → ℝ≥0∞ := fun p => ENNReal.ofReal
    (stableDensityAt α (1 - T) ((x : ℝ) - p.2.1 (T - p.1)) / stableDensity α 0)
  have hmEval := DLoc.measurable_eval₂.comp
    (measurable_snd.prodMk (measurable_const.sub measurable_fst : Measurable (fun p : ℝ≥0 × DLoc =>
      T - p.1)))
  have hH : Measurable H :=
    (((stableDensityAt_continuous hα).measurable.comp
      (measurable_const.sub hmEval)).div_const _).ennreal_ofReal
  have hfinite : ∀ f ∈ A, τ f < ⊤ := fun f hf =>
    (show τ f < (T : WithTop ℝ≥0) from hf).trans (WithTop.coe_lt_top _)
  have hbefore {f : DLoc} (hf : f ∈ A) (he : τ f = (passageTime x f : WithTop ℝ≥0)) :
      passageTime x f < T := by
    change τ f < (T : WithTop ℝ≥0) at hf
    exact WithTop.coe_lt_coe.mp (he ▸ hf)
  calc
    _ = ∫⁻ f in A, H (passageTime x f, DLoc.shiftAt τ f) ∂P := by
      apply setLIntegral_congr_fun_ae hA₀
      filter_upwards [ae_passageTime_eq_firstPassageBelow hα, ae_creeping_passageTime hα]
        with f hf hc hfA
      have he : τ f = (passageTime x f : WithTop ℝ≥0) := hf.1 x
      have hs : DLoc.shiftAt τ f = DLoc.shift (passageTime x f) f := by
        unfold DLoc.shiftAt
        rw [he]
        rfl
      have hsum : passageTime x f + (T - passageTime x f) = T := by
        rw [add_comm, tsub_add_cancel_of_le (hbefore hfA he).le]
      have hshift : (DLoc.shiftAt τ f).1 (T - passageTime x f) =
          f.1 T - f.1 (passageTime x f) := by
        rw [hs]
        change f.1 (passageTime x f + (T - passageTime x f)) - _ = _
        rw [hsum]
      dsimp only [H]
      rw [hshift, hc x]
      congr 3
      ring
    _ = ∫⁻ f in A, ∫⁻ g, H (passageTime x f, g) ∂P ∂P :=
      lintegral_past_shiftAt hα hτ hA hfinite hZ hH
    _ = _ := by
      apply setLIntegral_congr_fun_ae hA₀
      filter_upwards [ae_passageTime_eq_firstPassageBelow hα] with f hf hfA
      have hr := hbefore hfA (hf.1 x)
      have ht : ((T - passageTime x f : ℝ≥0) : ℝ) + (1 - T) =
          1 - (passageTime x f : ℝ) := by
        rw [NNReal.coe_sub hr.le]
        ring
      dsimp only [H]
      rw [lintegral_transitionDensity hα (tsub_pos_of_lt hr) (sub_pos.mpr hT1), ht]

/-- On each strict prefix, the weak minimum has the weighted Kendall density
(Theorem 12, `thm:Xbr`). -/
theorem measure_prefix_inf_le_eq_lintegral (hα : 1 < α ∧ α ≤ 2)
    {T x : ℝ≥0} (hT : 0 < T) (hT1 : (T : ℝ) < 1) (hx : 0 < x) :
    (stableBridgeLaw α : Measure (D 1 ℝ))
        {f | (⨅ t, restrict (E := ℝ) hT1.le f t) ≤ -(x : ℝ)} =
      ∫⁻ t in Ioo 0 (T : ℝ), ENNReal.ofReal
        (qKernel α t x * stableDensityAt α (1 - t) x / stableDensity α 0) := by
  rw [prefixWeight_eq_passage hα hT hT1, prefixWeight_strongMarkov hα (x := x) hT1]
  let Z : DLoc → ℝ := fun f => passageTime x f
  let F : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (stableDensityAt α (1 - t) x / stableDensity α 0)
  have hZ : Measurable Z := NNReal.continuous_coe.measurable.comp (measurable_passageTime x)
  have hF : Measurable F :=
    (((measurable_transitionDensity hα).comp
      ((measurable_const.sub measurable_id).prodMk measurable_const)).div_const _).ennreal_ofReal
  have hset : {f | firstPassageBelow x f < (T : WithTop ℝ≥0)} =ᵐ[(stableLocalLaw α : Measure DLoc)]
      Z ⁻¹' Iio (T : ℝ) := by
    filter_upwards [ae_passageTime_eq_firstPassageBelow hα] with f hf
    apply propext
    change firstPassageBelow x f < (T : WithTop ℝ≥0) ↔ (passageTime x f : ℝ) < (T : ℝ)
    rw [hf.1 x, WithTop.coe_lt_coe, NNReal.coe_lt_coe]
  change (∫⁻ f in _, F (Z f) ∂(stableLocalLaw α : Measure DLoc)) = _
  refine (setLIntegral_congr (f := F ∘ Z) hset).trans ?_
  refine (setLIntegral_map (μ := (stableLocalLaw α : Measure DLoc))
    measurableSet_Iio hF hZ).symm.trans ?_
  change (∫⁻ t in Iio (T : ℝ), F t ∂passageLaw α x) = _
  let Q : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (qKernel α t x)
  have hQ : Measurable Q :=
    ((measurable_qKernel α).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hdens : (fun t => ENNReal.ofReal (if 0 < t then qKernel α t x else 0)) =
      (Ioi (0 : ℝ)).indicator Q := by
    funext t
    by_cases ht : 0 < t <;> simp [Q, ht]
  rw [passageLaw_eq_qKernel hα x hx, hdens,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (hQ.indicator measurableSet_Ioi) hF
      measurableSet_Iio]
  have hprod : (Ioi (0 : ℝ)).indicator Q * F = (Ioi 0).indicator (Q * F) := by
    funext t
    by_cases ht : 0 < t <;> simp [ht]
  rw [hprod, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Iio]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [Pi.mul_apply, Q, F]
  exact (ENNReal.ofReal_mul (q := stableDensityAt α (1 - t) x / stableDensity α 0)
    (qKernel_nonneg hα ht.1 x.2)).symm.trans (congrArg ENNReal.ofReal (mul_div_assoc _ _ _).symm)

end StableBGWTailBounds.Theorem12
