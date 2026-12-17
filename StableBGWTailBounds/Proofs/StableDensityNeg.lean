/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs
import StableBGWTailBounds.Proofs.StableDensityNegAuxGaussian
import BGW.StableTrees.StablePositiveJumpsAnalysis
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The stable density at negative infinity

Exponential tilting and the saddle-point equivalent, used for Corollary 13.
-/

public section

open Complex MeasureTheory ProbabilityTheory Filter BGW.StableTrees
open scoped FourierTransform Topology

namespace StableBGWTailBounds

namespace StableDensityNeg

private noncomputable def tilted (a l y : ℝ) : ℂ :=
  ((Real.exp (-l * y) * Scalar.stableDensity a y : ℝ) : ℂ)

private theorem continuous_tilted {a : ℝ} (ha : 1 < a ∧ a ≤ 2) (l : ℝ) :
    Continuous (tilted a l) := by
  unfold tilted
  have := Scalar.continuous_stableDensity ha
  fun_prop

private theorem integrable_tilted {a l : ℝ} (ha : 1 < a ∧ a ≤ 2) (hl : 0 ≤ l) :
    Integrable (tilted a l) := by
  have h := integrable_exp_neg_mul_stableLaw ha hl
  rw [stableLaw_eq_withDensity ha] at h
  have hm := ENNReal.measurable_ofReal.comp (Scalar.continuous_stableDensity ha).measurable
  have hi := (integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h
  have hiReal : Integrable (fun y => Scalar.stableDensity a y * Real.exp (-l * y)) := by
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (stableDensity_nonneg ha _), smul_eq_mul] using hi
  refine (hiReal.ofReal (𝕜 := ℂ)).congr (Eventually.of_forall fun y => ?_)
  exact congrArg Complex.ofReal (mul_comm _ _)

private theorem fourier_tilted {a l : ℝ} (ha : 1 < a ∧ a ≤ 2) (hl : 0 < l) :
    𝓕 (tilted a l) = fun ξ : ℝ => Complex.exp (((l : ℂ) + (2 * Real.pi * ξ : ℝ) * I) ^ (a : ℂ)) := by
  funext ξ
  let w : ℂ := -(l : ℂ) - (2 * Real.pi * ξ : ℝ) * I
  have hw : w.re < 0 := by
    simpa [w, Complex.sub_re, Complex.mul_re] using neg_neg_of_pos hl
  have h := Scalar.complexMGF_eq_of_re_neg
    (fun s hs => integral_exp_neg_mul_stableLaw ha (lam := s) hs.le) hw
  change complexMGF id (stableLaw a : Measure ℝ) w = _ at h
  rw [complexMGF, stableLaw_eq_withDensity ha, integral_withDensity_eq_integral_toReal_smul
    (f := fun x => ENNReal.ofReal (Scalar.stableDensity a x))
    (ENNReal.measurable_ofReal.comp (Scalar.continuous_stableDensity ha).measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun y : ℝ => Complex.exp (w * id y))] at h
  have hneg : -w = (l : ℂ) + (2 * Real.pi * ξ : ℝ) * I := by dsimp [w]; ring
  rw [← hneg, ← h, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext y
  simp only [ENNReal.toReal_ofReal (stableDensity_nonneg ha y), Complex.real_smul, smul_eq_mul,
    tilted, Complex.ofReal_mul, Complex.ofReal_exp]
  rw [← mul_assoc, ← Complex.exp_add, mul_comm (Complex.exp _)]
  congr 2
  simp only [w, id_eq]
  push_cast
  ring

private theorem cpow_saddle (a : ℝ) {l : ℝ} (hl : 0 < l) (v : ℝ) :
    ((l : ℂ) + ((l * v : ℝ) : ℂ) * I) ^ (a : ℂ) =
      ((l ^ a : ℝ) : ℂ) * (1 + (v : ℂ) * I) ^ (a : ℂ) := by
  let w := 1 + (v : ℂ) * I
  have hw : w ≠ 0 := by
    intro hz
    have := congrArg Complex.re hz
    simp [w, Complex.add_re, Complex.mul_re] at this
  have he : (l : ℂ) + ((l * v : ℝ) : ℂ) * I = (l : ℂ) * w := by
    simp only [w, Complex.ofReal_mul]
    ring
  rw [he, cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne') hw),
    log_ofReal_mul hl hw, cpow_def_of_ne_zero hw, Real.rpow_def_of_pos hl,
    Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem saddle_identity {a l : ℝ} (ha : 1 < a) (ha2 : a < 2) (hl : 1 ≤ l) :
    Scalar.stableDensity a (-(a * l ^ (a - 1))) =
      (l / Real.sqrt (l ^ a) / (2 * Real.pi)) *
        Real.exp (-(a - 1) * l ^ a) * (∫ z, kernel a (l ^ a) z).re := by
  have ha' : 1 < a ∧ a ≤ 2 := ⟨ha, ha2.le⟩
  have hl0 : 0 < l := by linarith
  let L : ℝ := l ^ a
  let x : ℝ := a * l ^ (a - 1)
  let c : ℝ := l / Real.sqrt L / (2 * Real.pi)
  have hL : 1 ≤ L := Real.one_le_rpow hl (by linarith)
  have hc : 0 < c := by dsimp [c, L]; positivity
  have hx : l * x = a * L := by
    dsimp [x, L]
    rw [← mul_left_comm]
    congr 1
    calc
      l * l ^ (a - 1) = l ^ (1 : ℝ) * l ^ (a - 1) := by rw [Real.rpow_one]
      _ = l ^ a := by rw [← Real.rpow_add hl0]; congr 1; ring
  have hcarg (z : ℝ) : 2 * Real.pi * (c * z) = l * (z / Real.sqrt L) := by
    dsimp [c]
    field_simp
  have hfactor (z : ℝ) : (𝓕 (tilted a l)) (c * z) =
      Complex.exp ((L : ℂ) + ((a * L * (z / Real.sqrt L) : ℝ) : ℂ) * I) * kernel a L z := by
    rw [fourier_tilted ha' hl0]
    dsimp only
    rw [hcarg, cpow_saddle a hl0, kernel, ← Complex.exp_add]
    change Complex.exp ((L : ℂ) * _) = _
    congr 1
    unfold phase
    push_cast
    ring
  have hnorm (z : ℝ) : ‖(𝓕 (tilted a l)) (c * z)‖ = Real.exp L * ‖kernel a L z‖ := by
    rw [hfactor, norm_mul, Complex.norm_exp]
    simp [Complex.add_re, Complex.mul_re]
  have hFi : Integrable (𝓕 (tilted a l)) := by
    apply (integrable_comp_mul_left_iff _ hc.ne').mp
    refine (integrable_kernel ha ha2 hL).norm.const_mul (Real.exp L) |>.mono' ?_ ?_
    · rw [fourier_tilted ha' hl0]
      apply Continuous.aestronglyMeasurable
      apply Complex.continuous_exp.comp
      refine continuous_iff_continuousAt.mpr fun z => ?_
      have hz : (l : ℂ) + (2 * Real.pi * (c * z) : ℝ) * I ∈ slitPlane :=
        Or.inl (by simpa [Complex.add_re, Complex.mul_re] using hl0)
      exact (continuousAt_cpow_const hz).comp
        (f := fun z : ℝ => (l : ℂ) + (2 * Real.pi * (c * z) : ℝ) * I) (by fun_prop)
    · exact Eventually.of_forall fun z => (hnorm z).le
  have hinv := congrFun ((continuous_tilted ha' l).fourierInv_fourier_eq
    (integrable_tilted ha' hl0.le) hFi) (-x)
  rw [Real.fourierInv_eq'] at hinv
  let f : ℝ → ℂ := fun ξ =>
    Complex.exp ((↑(2 * Real.pi * inner ℝ ξ (-x)) : ℂ) * I) * (𝓕 (tilted a l)) ξ
  change (∫ ξ, f ξ) = tilted a l (-x) at hinv
  have hscaled (z : ℝ) : f (c * z) = (Real.exp L : ℂ) * kernel a L z := by
    unfold f
    rw [hfactor, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_exp]
    congr 2
    rw [show (inner ℝ (c * z) (-x) : ℝ) = (c * z) * (-x) by simp [RCLike.inner_apply, mul_comm],
      ← mul_assoc (2 * Real.pi), hcarg]
    push_cast
    have hxc := congrArg Complex.ofReal hx
    push_cast at hxc
    linear_combination (-((z : ℂ) / (Real.sqrt L : ℂ)) * I) * hxc
  have hscale := Measure.integral_comp_mul_left f c
  simp_rw [hscaled, integral_const_mul, hinv, abs_of_pos (inv_pos.mpr hc)] at hscale
  have hr := congrArg Complex.re hscale
  simp only [Complex.re_ofReal_mul, Complex.real_smul, tilted, Complex.ofReal_re, neg_mul_neg] at hr
  have hexp : Real.exp (-(a - 1) * L) * Real.exp (l * x) = Real.exp L := by
    rw [← Real.exp_add, hx]
    congr 1
    ring
  change Scalar.stableDensity a (-x) =
    c * Real.exp (-(a - 1) * L) * (∫ z, kernel a L z).re
  apply (mul_left_cancel₀ (Real.exp_ne_zero (l * x)))
  calc
    Real.exp (l * x) * Scalar.stableDensity a (-x) =
        c * (Real.exp L * (∫ z, kernel a L z).re) := by
      rw [hr]
      field_simp
    _ = _ := by rw [← hexp]; ring

end StableDensityNeg

private theorem gaussian_normalization {a : ℝ} (ha : 1 < a) :
    Real.sqrt (2 * Real.pi / (a * (a - 1))) / (2 * Real.pi) =
      1 / (Real.sqrt a * Real.sqrt (2 * Real.pi * (a - 1))) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hp := Real.pi_pos
  rw [show 2 * Real.pi / (a * (a - 1)) =
      (2 * Real.pi) ^ 2 / (a * (2 * Real.pi * (a - 1))) by field_simp]
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_mul ha0.le]
  field_simp

/-- The asymptotic equivalent of the stable density at `-∞`, used for Corollary 13. -/
theorem stableDensity_neg_isEquivalent {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    Asymptotics.IsEquivalent atTop (fun x : ℝ => Scalar.stableDensity α (-x))
      (fun x => α ^ (-1 / (2 * (α - 1))) / Real.sqrt (2 * Real.pi * (α - 1)) *
        x ^ ((2 - α) / (2 * (α - 1))) *
        Real.exp (-((α - 1) * α ^ (-α / (α - 1)) * x ^ (α / (α - 1))))) := by
  have ha : 0 < α := by linarith
  have ha1 : 0 < α - 1 := by linarith
  have hp := Real.pi_pos
  let l : ℝ → ℝ := fun x => (x / α) ^ (1 / (α - 1))
  let G := Real.sqrt (2 * Real.pi / (α * (α - 1)))
  have hG : 0 < G := by dsimp [G]; positivity
  have hlTop : Tendsto l atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 1 / (α - 1) by positivity)).comp (tendsto_id.atTop_div_const ha)
  have hLTop : Tendsto (fun x => l x ^ α) atTop atTop :=
    (tendsto_rpow_atTop ha).comp hlTop
  have hratio := ((StableDensityNeg.tendsto_integral_kernel_re hα hα2).comp hLTop).div_const G
  rw [div_self hG.ne'] at hratio
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · refine hratio.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlTop.eventually (eventually_ge_atTop (1 : ℝ))]
      with x hx hl
    have hl0 : 0 < l x := by linarith
    have hsaddle : α * l x ^ (α - 1) = x := by
      dsimp [l]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha1.ne', Real.rpow_one]
      field_simp
    have hpower (p : ℝ) : l x ^ p = x ^ (p / (α - 1)) * α ^ (-p / (α - 1)) := by
      dsimp [l]
      rw [← Real.rpow_mul (by positivity),
        show 1 / (α - 1) * p = p / (α - 1) by ring,
        Real.div_rpow hx.le ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le, neg_div]
    have hscale : l x / Real.sqrt (l x ^ α) = l x ^ ((2 - α) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl0.le,
        show (2 - α) / 2 = 1 - α * (1 / 2) by ring, Real.rpow_sub hl0, Real.rpow_one]
    have hpre :
        l x / Real.sqrt (l x ^ α) / (2 * Real.pi) * G =
          α ^ (-1 / (2 * (α - 1))) / Real.sqrt (2 * Real.pi * (α - 1)) *
            x ^ ((2 - α) / (2 * (α - 1))) := by
      rw [hscale, hpower, div_mul_eq_mul_div, mul_div_assoc]
      change _ * (Real.sqrt (2 * Real.pi / (α * (α - 1))) / (2 * Real.pi)) = _
      rw [gaussian_normalization hα, Real.sqrt_eq_rpow α,
        show (2 - α) / 2 / (α - 1) = (2 - α) / (2 * (α - 1)) by field_simp]
      have hαpow :
          α ^ (-((2 - α) / 2) / (α - 1)) / α ^ (1 / 2 : ℝ) =
            α ^ (-1 / (2 * (α - 1))) := by
        rw [← Real.rpow_sub ha]
        congr 1
        field_simp
        ring
      rw [← hαpow]
      ring
    have hexponent : -(α - 1) * l x ^ α =
        -((α - 1) * α ^ (-α / (α - 1)) * x ^ (α / (α - 1))) := by rw [hpower]; ring
    have hden := congrArg (fun u : ℝ => u * Real.exp (-(α - 1) * l x ^ α)) hpre
    rw [hexponent] at hden
    have hdensity := StableDensityNeg.saddle_identity hα hα2 (l := l x) hl
    rw [hsaddle] at hdensity
    simp only [Function.comp_apply, Pi.div_apply]
    rw [← hden, hdensity, ← hexponent]
    have hc : 0 < l x / Real.sqrt (l x ^ α) / (2 * Real.pi) := by positivity
    field_simp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    positivity

end StableBGWTailBounds
