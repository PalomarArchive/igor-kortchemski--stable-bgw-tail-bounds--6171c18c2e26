/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs
public import BGW.StableTrees.StableUniqueMinimum
public import BGW.Skorokhod.ReverseBridge
public import BGW.StableTrees.StablePassageSubordinator
import BGW.StableTrees.StableBridgeMinimum
import BGW.StableTrees.StableContinuousMinimum
import BGW.StableTrees.StableBridgeClosed

/-!
# Reversal and prefix minima for Theorem 12
-/

public section

open MeasureTheory ProbabilityTheory Filter Set BGW BGW.StableTrees BGW.Skorokhod
open scoped ENNReal NNReal unitInterval

namespace StableBGWTailBounds

/-- At a continuous generalized minimum, reversal turns the minimum into the supremum
in Theorem 12 (`thm:Xbr`). -/
lemma iSup_reverseBridge_of_continuous_minimum
    (f : D 1 ℝ) (g : I) (hc : ContinuousAt f g) (hg : IsGenMinimizer f g) :
    (⨆ t, reverseBridge f t) = -(⨅ t, f t) := by
  apply le_antisymm
  · apply ciSup_le
    intro s
    rw [reverseBridge_apply]
    exact neg_le_neg ((iInf_le_genVal f _).trans (min_le_left _ _))
  · let r : I := ⟨1 - g, by linarith [g.2.2], by linarith [g.2.1]⟩
    have hr : (⟨1 - (r : ℝ), by linarith [r.2.2], by linarith [r.2.1]⟩ : I) = g :=
      Subtype.ext (sub_sub_cancel 1 (g : ℝ))
    have hl := hc.continuousWithinAt (s := Iic g) |>.leftLim_eq
    have hmin : f g = ⨅ t, f t := by
      simpa only [IsGenMinimizer, genVal, hl, min_self] using hg
    calc
      -(⨅ t, f t) = reverseBridge f r := by rw [reverseBridge_apply, hr, hl, hmin]
      _ ≤ ⨆ t, reverseBridge f t := le_ciSup (isBounded_range _).bddAbove r

namespace Theorem12

/-- The bridge's weak upper tail equals its weak lower tail by reversal
(Theorem 12, `thm:Xbr`). -/
theorem measure_sup_ge_eq_measure_inf_le {α : ℝ} (hα : 1 < α ∧ α ≤ 2) (u : ℝ) :
    (stableBridgeLaw α : Measure (D 1 ℝ)) {f | u ≤ ⨆ t, f t} =
      (stableBridgeLaw α : Measure (D 1 ℝ)) {f | (⨅ t, f t) ≤ -u} := by
  have hm : MeasurableSet {f : D 1 ℝ | u ≤ ⨆ t, f t} :=
    measurableSet_le measurable_const (lipschitzWith_one_iSup zero_le_one).continuous.measurable
  conv_lhs => rw [← map_reverseBridge_stableBridgeLaw hα,
    Measure.map_apply measurable_reverseBridge hm]
  apply measure_congr
  filter_upwards [stableBridgeLaw_ae_existsUnique_continuous_minimizer hα] with f hf
  obtain ⟨_, g, _, _, hc, hg, _⟩ := hf
  apply propext
  change (u ≤ ⨆ t, reverseBridge f t) ↔ (⨅ t, f t) ≤ -u
  rw [iSup_reverseBridge_of_continuous_minimum f g hc hg]
  constructor <;> intro h <;> linarith

/-- A weak minimum of a positive-length prefix is equivalent almost surely to strict
passage before its endpoint (Theorem 12, `thm:Xbr`). -/
theorem ae_prefix_iInf_le_iff_passage_lt {α : ℝ} (hα : 1 < α ∧ α ≤ 2)
    {T x : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ f ∂(stableLocalLaw α : Measure DLoc),
      ((⨅ t, DLoc.restrict T f t) ≤ -(x : ℝ)) ↔
        firstPassageBelow x f < (T : WithTop ℝ≥0) := by
  have hmin := stableProcessLaw_ae_unique_continuous_minimum hα (NNReal.coe_pos.mpr hT)
  rw [← map_restrict_stableLocalLaw hα hT] at hmin
  filter_upwards [ae_of_ae_map (DLoc.measurable_restrict T).aemeasurable hmin,
    ae_firstHitBelow_eq_firstPassageBelow hα x] with f hf heq
  obtain ⟨g, _, hgT, hc, hg, _⟩ := hf
  have hval : DLoc.restrict T f g = ⨅ t, DLoc.restrict T f t := by
    simpa only [(hc.continuousWithinAt (s := Iic g)).leftLim_eq, min_self] using hg
  constructor
  · intro h
    let r : ℝ≥0 := ⟨g, g.2.1⟩
    have hhit : firstHitBelow x f ≤ (r : WithTop ℝ≥0) :=
      sInf_le (show ∃ v : ℝ≥0, (r : WithTop ℝ≥0) = v ∧ f.1 v ≤ -(x : ℝ) from
        ⟨r, rfl, hval.trans_le h⟩)
    rw [← heq]
    exact hhit.trans_lt (WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hgT))
  · intro h
    obtain ⟨v, hv, hfv⟩ := exists_eval_lt_of_firstPassageBelow_lt h
    let t : Icc (0 : ℝ) (T : ℝ) := ⟨v, v.2, NNReal.coe_le_coe.mpr hv.le⟩
    exact (ciInf_le (isBounded_range (DLoc.restrict T f)).bddBelow t).trans hfv.le

end Theorem12
end StableBGWTailBounds
