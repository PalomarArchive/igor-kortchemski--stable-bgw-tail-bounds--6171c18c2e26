/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The elementary Laplace limit for Corollary 13

Direct linear scaling and dominated convergence for the integral of Corollary 13 (label `cor:Xbr`).
-/

public section

open MeasureTheory Filter Set
open scoped Topology Real

namespace StableBGWTailBounds.BridgeLaplace

private noncomputable def laplaceIntegrand (r m L s : ℝ) : ℝ :=
  s * (1 - s) ^ (-m) * Real.exp (-L * (1 - s) ^ (-r))

private noncomputable def laplaceDct (r m L y : ℝ) : ℝ :=
  (Ioo 0 L).indicator (fun y =>
    y * (1 - y / L) ^ (-m) * Real.exp (-L * ((1 - y / L) ^ (-r) - 1))) y

private noncomputable def laplaceLimit (r y : ℝ) : ℝ :=
  (Ioi 0).indicator (fun y => y * Real.exp (-(r * y))) y

private noncomputable def laplaceBound (r y : ℝ) : ℝ :=
  (Ioi 0).indicator (fun y => y * Real.exp (-(r / 2 * y))) y

private theorem hasDerivAt_one_sub_rpow (r : ℝ) :
    HasDerivAt (fun z : ℝ => (1 - z) ^ (-r)) r 0 := by
  have hinner : HasDerivAt (fun z : ℝ => 1 - z) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hout := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -r) (Or.inl one_ne_zero)
  have hcomp := hout.comp_of_eq 0 hinner (by norm_num)
  convert hcomp using 1 <;> simp [Function.comp_def]

private theorem one_add_mul_le_one_sub_rpow {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    1 + r * (1 - z) ≤ z ^ (-r) := by
  have hlog : 1 - z ≤ -Real.log z := by
    have h := Real.log_le_sub_one_of_pos hz
    linarith
  calc
    1 + r * (1 - z) ≤ Real.exp (r * (1 - z)) := by
      simpa [add_comm] using Real.add_one_le_exp (r * (1 - z))
    _ ≤ Real.exp (-r * Real.log z) := Real.exp_le_exp.mpr (by nlinarith)
    _ = z ^ (-r) := by rw [Real.rpow_def_of_pos hz]; ring_nf

private theorem rpow_exp_bound {r m L z : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hL : 2 * m / r ≤ L) (hz : 0 < z) (hz1 : z < 1) :
    z ^ (-m) * Real.exp (-L * (z ^ (-r) - 1)) ≤ Real.exp (-(L * (z ^ (-r) - 1) / 2)) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hwpos : 0 < z ^ (-r) := Real.rpow_pos_of_pos hz _
  have hw : 1 ≤ z ^ (-r) := by
    have h := one_add_mul_le_one_sub_rpow hr hz
    have hzle : 0 ≤ 1 - z := by linarith
    nlinarith
  have hlog : 0 ≤ Real.log (z ^ (-r)) := Real.log_nonneg hw
  have hlogw : Real.log (z ^ (-r)) ≤ z ^ (-r) - 1 := by
    have h := Real.add_one_le_exp (Real.log (z ^ (-r)))
    rw [Real.exp_log hwpos] at h
    linarith
  have hscale : 0 ≤ m / r := div_nonneg hm.le hr.le
  have hLnonneg : 0 ≤ L := le_trans (div_nonneg (mul_nonneg (by norm_num) hm.le) hr.le) hL
  have hcoeff : m / r ≤ L / 2 := by
    have hh := (div_le_iff₀ hr).mp hL
    apply (div_le_iff₀ hr).2
    nlinarith
  have hdom : m / r * Real.log (z ^ (-r)) ≤ L / 2 * (z ^ (-r) - 1) := by
    exact (mul_le_mul_of_nonneg_right hcoeff hlog).trans
      (mul_le_mul_of_nonneg_left hlogw (by positivity))
  have hzpow : z ^ (-m) = (z ^ (-r)) ^ (m / r) := by
    rw [← Real.rpow_mul hz.le]
    congr 1
    field_simp
  rw [hzpow, Real.rpow_def_of_pos hwpos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [mul_comm (Real.log (z ^ (-r))) (m / r)]
  linarith

private theorem laplaceDct_bound {r m L y : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hL : max 1 (2 * m / r) ≤ L) :
    ‖laplaceDct r m L y‖ ≤ laplaceBound r y := by
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hLm : 2 * m / r ≤ L := (le_max_right _ _).trans hL
  by_cases hy : 0 < y
  swap
  · simp [laplaceDct, laplaceBound, hy]
  by_cases hyL : y < L
  swap
  · simp [laplaceDct, laplaceBound, hy, hyL]
    positivity
  have hz : 0 < 1 - y / L := by
    have : y / L < 1 := (div_lt_one hLpos).mpr hyL
    linarith
  have hz1 : 1 - y / L < 1 := by
    have : 0 < y / L := div_pos hy hLpos
    linarith
  have hbound := rpow_exp_bound hr hm hLm hz hz1
  have hw := one_add_mul_le_one_sub_rpow hr hz
  have hw' : r * y ≤ L * ((1 - y / L) ^ (-r) - 1) := by
    have hrec : 1 - (1 - y / L) = y / L := by ring
    rw [hrec] at hw
    have hmul := mul_le_mul_of_nonneg_left hw hLpos.le
    have hcancel : L * (1 + r * (y / L)) = L + r * y := by field_simp
    rw [hcancel] at hmul
    linarith
  have hraw_nonneg : 0 ≤ y * (1 - y / L) ^ (-m) *
      Real.exp (-L * ((1 - y / L) ^ (-r) - 1)) := by positivity
  rw [laplaceDct, indicator_of_mem (show y ∈ Ioo 0 L from ⟨hy, hyL⟩), Real.norm_eq_abs,
    abs_of_nonneg hraw_nonneg, laplaceBound, indicator_of_mem (show y ∈ Ioi 0 from hy)]
  have hexp : (1 - y / L) ^ (-m) * Real.exp (-L * ((1 - y / L) ^ (-r) - 1)) ≤
      Real.exp (-(r / 2 * y)) := by
    calc
      _ ≤ Real.exp (-(L * ((1 - y / L) ^ (-r) - 1) / 2)) := hbound
      _ ≤ Real.exp (-(r / 2 * y)) := by
        apply Real.exp_le_exp.mpr
        linarith
  calc
    y * (1 - y / L) ^ (-m) * Real.exp (-L * ((1 - y / L) ^ (-r) - 1)) =
        y * ((1 - y / L) ^ (-m) * Real.exp (-L * ((1 - y / L) ^ (-r) - 1))) := by ring
    _ ≤ y * Real.exp (-(r / 2 * y)) := by gcongr

private theorem laplaceDct_aestronglyMeasurable {r m L : ℝ} (hL : 0 < L) :
    AEStronglyMeasurable (laplaceDct r m L) volume := by
  unfold laplaceDct
  rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo]
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
  intro y hy
  apply ContinuousAt.continuousWithinAt
  have hz : 1 - y / L ≠ 0 := by
    have hyL : y / L < 1 := (div_lt_one hL).mpr hy.2
    exact sub_ne_zero.mpr (ne_of_gt hyL)
  have hbase : ContinuousAt (fun y : ℝ => 1 - y / L) y := by fun_prop
  have hrpow := hbase.rpow_const (p := -r) (Or.inl hz)
  have hmpow := hbase.rpow_const (p := -m) (Or.inl hz)
  have harg : ContinuousAt (fun y : ℝ => -L * ((1 - y / L) ^ (-r) - 1)) y :=
    continuousAt_const.mul (hrpow.sub continuousAt_const)
  exact (continuousAt_id.mul hmpow).mul harg.rexp

private theorem tendsto_laplaceDct (r m y : ℝ) :
    Tendsto (fun L => laplaceDct r m L y) atTop (𝓝 (laplaceLimit r y)) := by
  by_cases hy : 0 < y
  swap
  · simp only [laplaceDct, laplaceLimit, indicator_apply]
    simp [Set.mem_Ioi, hy]
  have hdiv : Tendsto (fun L : ℝ => y / L) atTop (𝓝 0) := tendsto_id.const_div_atTop y
  have hdivWithin : Tendsto (fun L : ℝ => y / L) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv <|
      (eventually_gt_atTop 0).mono fun L hL => div_pos hy hL
  have hslope := (hasDerivAt_one_sub_rpow r).tendsto_slope_zero_right.comp hdivWithin
  have hslope' : Tendsto (fun L : ℝ => (y / L)⁻¹ * ((1 - y / L) ^ (-r) - 1))
      atTop (𝓝 r) := by
    change Tendsto (fun L : ℝ => (y / L)⁻¹ •
      ((1 - (0 + y / L)) ^ (-r) - (1 - 0) ^ (-r))) atTop (𝓝 r) at hslope
    simpa only [smul_eq_mul, zero_add, sub_zero, Real.one_rpow] using hslope
  have hexponent : Tendsto (fun L : ℝ => L * ((1 - y / L) ^ (-r) - 1)) atTop (𝓝 (r * y)) := by
    have hmul := hslope'.mul_const y
    refine hmul.congr' ((eventually_gt_atTop 0).mono fun L hL => ?_)
    field_simp [hL.ne']
  have hpow : Tendsto (fun L : ℝ => (1 - y / L) ^ (-m)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun L : ℝ => 1 - y / L) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hdiv
    simpa using hbase.rpow_const (Or.inl (by norm_num : (1 - (0 : ℝ)) ≠ 0))
  have hraw : Tendsto (fun L : ℝ =>
      y * (1 - y / L) ^ (-m) * Real.exp (-(L * ((1 - y / L) ^ (-r) - 1)))) atTop
      (𝓝 (y * Real.exp (-(r * y)))) := by
    simpa using (tendsto_const_nhds.mul hpow).mul hexponent.neg.rexp
  simp only [laplaceLimit, indicator_of_mem (show y ∈ Ioi 0 from hy)]
  apply Tendsto.congr' _ hraw
  filter_upwards [eventually_gt_atTop y] with L hLy
  simp only [laplaceDct, indicator_of_mem (show y ∈ Ioo 0 L from ⟨hy, hLy⟩), neg_mul]

private theorem integrable_laplaceBound {r : ℝ} (hr : 0 < r) : Integrable (laplaceBound r) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ)) (b := r / 2)
    (by norm_num) zero_lt_one (half_pos hr)
  have hi : Integrable ((Ioi 0).indicator
      (fun y : ℝ => y ^ (1 : ℝ) * Real.exp (-(r / 2) * y ^ (1 : ℝ)))) :=
    (integrable_indicator_iff measurableSet_Ioi).2 h
  apply hi.congr
  filter_upwards with y
  by_cases hy : y ∈ Ioi 0
  · simp [laplaceBound, hy, Real.rpow_one]
  · simp [laplaceBound, hy]

private theorem integral_laplaceLimit {r : ℝ} (hr : 0 < r) :
    (∫ y, laplaceLimit r y) = 1 / r ^ 2 := by
  unfold laplaceLimit
  rw [integral_indicator measurableSet_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (by norm_num) hr
  calc
    (∫ y in Ioi 0, y * Real.exp (-(r * y))) =
        ∫ y in Ioi 0, y ^ ((2 : ℝ) - 1) * Real.exp (-(r * y)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      norm_num [Real.rpow_one]
    _ = (1 / r) ^ (2 : ℝ) * Real.Gamma 2 := h
    _ = 1 / r ^ 2 := by
      simp

private theorem tendsto_integral_laplaceDct {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    Tendsto (fun L => ∫ y, laplaceDct r m L y) atTop (𝓝 (1 / r ^ 2)) := by
  rw [← integral_laplaceLimit hr]
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (laplaceBound r)
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact laplaceDct_aestronglyMeasurable hL
  · filter_upwards [eventually_ge_atTop (max 1 (2 * m / r))] with L hL
    exact Eventually.of_forall fun y => laplaceDct_bound hr hm hL
  · exact integrable_laplaceBound hr
  · exact Eventually.of_forall fun y => tendsto_laplaceDct r m y

private theorem eventually_integrable_laplaceDct {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    ∀ᶠ L in atTop, Integrable (laplaceDct r m L) := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (max 1 (2 * m / r))] with L hL hLm
  exact (integrable_laplaceBound hr).mono' (laplaceDct_aestronglyMeasurable hL)
    (Eventually.of_forall fun y => laplaceDct_bound hr hm hLm)

private theorem scaled_laplaceIntegrand_div {r m L y : ℝ} (hL : 0 < L) :
    L * Real.exp L * laplaceIntegrand r m L (y / L) =
      y * (1 - y / L) ^ (-m) * Real.exp (-L * ((1 - y / L) ^ (-r) - 1)) := by
  unfold laplaceIntegrand
  calc
    L * Real.exp L * ((y / L) * (1 - y / L) ^ (-m) *
        Real.exp (-L * (1 - y / L) ^ (-r))) =
        y * (1 - y / L) ^ (-m) *
          (Real.exp L * Real.exp (-L * (1 - y / L) ^ (-r))) := by
      field_simp [hL.ne']
    _ = y * (1 - y / L) ^ (-m) * Real.exp (L + -L * (1 - y / L) ^ (-r)) := by
      rw [Real.exp_add]
    _ = y * (1 - y / L) ^ (-m) * Real.exp (-L * ((1 - y / L) ^ (-r) - 1)) := by
      congr 2
      ring

private theorem scaled_laplace_integral_eq_dct {r m L : ℝ} (hL : 0 < L) :
    L ^ 2 * Real.exp L * (∫ s in (0 : ℝ)..1, laplaceIntegrand r m L s) =
      ∫ y, laplaceDct r m L y := by
  calc
    L ^ 2 * Real.exp L * (∫ s in (0 : ℝ)..1, laplaceIntegrand r m L s) =
        L * Real.exp L * (L * ∫ s in (0 : ℝ)..1, laplaceIntegrand r m L s) := by ring
    _ = L * Real.exp L * (∫ y in (0 : ℝ)..L, laplaceIntegrand r m L (y / L)) := by
      rw [intervalIntegral.integral_comp_div _ hL.ne']
      simp [hL.ne']
    _ = ∫ y in (0 : ℝ)..L, L * Real.exp L * laplaceIntegrand r m L (y / L) := by
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ y in (0 : ℝ)..L,
        y * (1 - y / L) ^ (-m) * Real.exp (-L * ((1 - y / L) ^ (-r) - 1)) := by
      apply intervalIntegral.integral_congr
      intro y hy
      exact scaled_laplaceIntegrand_div hL
    _ = ∫ y in Ioo 0 L,
        y * (1 - y / L) ^ (-m) * Real.exp (-L * ((1 - y / L) ^ (-r) - 1)) := by
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    _ = ∫ y, laplaceDct r m L y := by
      unfold laplaceDct
      rw [integral_indicator measurableSet_Ioo]

/-- The elementary Laplace integral used in Corollary 13 is eventually interval-integrable. -/
theorem eventually_intervalIntegrable_laplaceIntegrand {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    ∀ᶠ L in atTop, IntervalIntegrable
      (fun s => s * (1 - s) ^ (-m) * Real.exp (-L * (1 - s) ^ (-r))) volume 0 1 := by
  filter_upwards [eventually_integrable_laplaceDct hr hm, eventually_gt_atTop 0] with L hi hL
  have hscaled : IntervalIntegrable
      (fun y => L * Real.exp L * laplaceIntegrand r m L (y / L)) volume 0 L := by
    apply hi.intervalIntegrable.congr_uIoo
    intro y hy
    rw [uIoo_of_le hL.le] at hy
    rw [laplaceDct, indicator_of_mem hy]
    exact (scaled_laplaceIntegrand_div hL).symm
  have hmul := hscaled.mul_const (L * Real.exp L)⁻¹
  have hraw : IntervalIntegrable (fun y => laplaceIntegrand r m L (y / L)) volume 0 L := by
    apply hmul.congr
    intro y hy
    dsimp only
    field_simp [hL.ne', Real.exp_ne_zero]
  have hraw' : IntervalIntegrable (fun y => laplaceIntegrand r m L (L⁻¹ * y)) volume
      (0 / L⁻¹) (1 / L⁻¹) := by
    convert hraw using 1 <;> simp [div_eq_mul_inv, mul_comm]
  have hcomp := (IntervalIntegrable.comp_mul_left_iff (f := laplaceIntegrand r m L)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := L⁻¹) (inv_ne_zero hL.ne')).mp hraw'
  change IntervalIntegrable (laplaceIntegrand r m L) volume 0 1
  simpa using hcomp

/-- The scaled Laplace limit (18) in the proof of Corollary 13. -/
theorem tendsto_scaled_laplace_integral {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    Tendsto (fun L : ℝ => L ^ 2 * Real.exp L *
      ∫ s in (0 : ℝ)..1, s * (1 - s) ^ (-m) * Real.exp (-L * (1 - s) ^ (-r)))
      atTop (𝓝 (1 / r ^ 2)) := by
  apply Tendsto.congr' _ (tendsto_integral_laplaceDct hr hm)
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact (scaled_laplace_integral_eq_dct hL).symm

end StableBGWTailBounds.BridgeLaplace
