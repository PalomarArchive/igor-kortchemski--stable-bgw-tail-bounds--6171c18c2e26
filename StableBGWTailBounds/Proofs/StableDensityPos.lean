/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs
import StableBGWTailBounds.Proofs.StableDensityPosAuxFourier
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The stable density at positive infinity

The positive density equivalent used in Corollary 13 (label `cor:Xbr`).
-/

public section

open Complex Filter MeasureTheory Set BGW.StableTrees
open scoped Topology

namespace StableBGWTailBounds

/-- The gamma factor in the positive stable density equivalent is positive for `1 < α < 2`. -/
theorem gamma_neg_pos_of_one_lt_lt_two {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    0 < Real.Gamma (-α) := by
  have h₁ : -α ≠ 0 := by linarith
  have h₂ : -α + 1 ≠ 0 := by linarith
  have hp := Real.Gamma_pos_of_pos (show 0 < 2 - α by linarith)
  rw [show 2 - α = (-α + 1) + 1 by ring, Real.Gamma_add_one h₂, Real.Gamma_add_one h₁,
    ← mul_assoc] at hp
  exact pos_of_mul_pos_right hp (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))

namespace StableDensityPos

private theorem scaled_cpow_eq {x : ℝ} (hx : 0 < x) (h : ℝ) :
    (↑(x ^ h) : ℂ) * (1 + (x : ℂ) * I) ^ (-(h : ℂ)) =
      ((↑(x⁻¹) : ℂ) + I) ^ (-(h : ℂ)) := by
  let w : ℂ := (↑(x⁻¹) : ℂ) + I
  have hw : w ≠ 0 := by
    intro hz
    have := congrArg Complex.im hz
    simp [w, Complex.add_im] at this
  have hxw : 1 + (x : ℂ) * I = (x : ℂ) * w := by
    dsimp only [w]
    rw [mul_add, ← Complex.ofReal_mul, mul_inv_cancel₀ hx.ne', Complex.ofReal_one]
  change _ = w ^ _
  rw [hxw, cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hw),
    log_ofReal_mul hx hw, add_mul, Complex.exp_add, ← cpow_def_of_ne_zero hw,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos hx, Real.rpow_neg hx.le, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hx h).ne', Complex.ofReal_one, one_mul]

private theorem tendsto_scaled_cpow (h : ℝ) :
    Tendsto (fun x : ℝ => (↑(x ^ h) : ℂ) * (1 + (x : ℂ) * I) ^ (-(h : ℂ)))
      atTop (𝓝 (I ^ (-(h : ℂ)))) := by
  have hi : I ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (by simp))
  have hs : Tendsto (fun x : ℝ => (↑(x⁻¹) : ℂ) + I) atTop (𝓝 I) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.add_const I
  refine ((continuousAt_cpow_const (b := -(h : ℂ)) hi).tendsto.comp hs).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (scaled_cpow_eq hx h).symm

private theorem tendsto_scaled_remainder {a : ℝ} (ha : 1 < a) (ha2 : a < 2) :
    Tendsto (fun x : ℝ => (↑(x ^ (a - 1)) : ℂ) * halfFourier (remainder a) x)
      atTop (𝓝 0) := by
  let C := ∫ t in Ioi (0 : ℝ), ‖remainderDeriv a t‖
  refine squeeze_zero_norm' (a := fun x : ℝ => C * x ^ (a - 2)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    calc
      _ ≤ x ^ (a - 1) * (C / x) :=
        mul_le_mul_of_nonneg_left (norm_halfFourier_remainder_le ha ha2.le hx)
          (Real.rpow_nonneg hx.le _)
      _ = C * x ^ (a - 2) := by
        rw [show a - 2 = (a - 1) - 1 by ring, Real.rpow_sub hx (a - 1) 1, Real.rpow_one]
        ring
  · have h := (tendsto_rpow_neg_atTop (sub_pos.mpr ha2)).const_mul C
    simpa [show -(2 - a) = a - 2 by ring] using h

private theorem gammaCoeff_mul_Gamma {a : ℝ} (ha : 1 < a) :
    gammaCoeff a * (Real.Gamma (a - 1) : ℂ) =
      (Real.Gamma (a + 1) : ℂ) * phase a := by
  have h : Real.Gamma (a + 1) = a * ((a - 1) * Real.Gamma (a - 1)) := by
    rw [Real.Gamma_add_one (show a ≠ 0 by linarith),
      ← Real.Gamma_add_one (show a - 1 ≠ 0 by linarith), sub_add_cancel]
  rw [h, gammaCoeff]
  push_cast
  ring

private theorem phase_mul_I_cpow_re (a : ℝ) :
    (phase a * I ^ (-(↑(a - 1) : ℂ))).re = Real.sin (Real.pi * a) := by
  rw [phase, cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I, ← Complex.exp_add]
  rw [show (↑(-(Real.pi * a / 2)) : ℂ) * I + (↑Real.pi / 2 * I) * (-(↑(a - 1) : ℂ)) =
      (↑(-(Real.pi * a - Real.pi / 2)) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_sub_pi_div_two]

private theorem gamma_reflection_constant {a : ℝ} (ha : 1 < a) (ha2 : a < 2) :
    -(Real.Gamma (a + 1) * Real.sin (Real.pi * a)) / Real.pi = 1 / Real.Gamma (-a) := by
  have hg := gamma_neg_pos_of_one_lt_lt_two ha ha2
  have hg' := Real.Gamma_pos_of_pos (show 0 < a + 1 by linarith)
  have he := Real.Gamma_mul_Gamma_one_sub (-a)
  rw [show 1 - -a = a + 1 by ring, mul_neg, Real.sin_neg, div_neg] at he
  have hs : Real.sin (Real.pi * a) ≠ 0 := by
    intro hz
    rw [hz, div_zero, neg_zero] at he
    exact (mul_pos hg hg').ne' he
  have he' : Real.Gamma (-a) * Real.Gamma (a + 1) * Real.sin (Real.pi * a) = -Real.pi := by
    rw [he, neg_mul, div_mul_cancel₀ _ hs]
  apply (div_eq_div_iff Real.pi_ne_zero hg.ne').2
  linear_combination -he'

end StableDensityPos

open StableDensityPos

/-- The positive stable density equivalent used in Corollary 13 (label `cor:Xbr`). -/
theorem tendsto_stableDensity_pos_scaled {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    Tendsto (fun x : ℝ => x ^ (α + 1) * Scalar.stableDensity α x) atTop
      (𝓝 (1 / Real.Gamma (-α))) := by
  have h := ((tendsto_scaled_cpow (α - 1)).const_mul
      (gammaCoeff α * (Real.Gamma (α - 1) : ℂ))).add (tendsto_scaled_remainder hα hα2)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  have hlim := hr.neg.div_const Real.pi
  simp only [add_zero, Function.comp_apply] at hlim
  have hc : -(gammaCoeff α * (Real.Gamma (α - 1) : ℂ) * I ^ (-(↑(α - 1) : ℂ))).re /
      Real.pi = 1 / Real.Gamma (-α) := by
    rw [gammaCoeff_mul_Gamma hα, mul_assoc, Complex.re_ofReal_mul, phase_mul_I_cpow_re,
      gamma_reflection_constant hα hα2]
  rw [hc] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (StableDensityPos.stableDensity_scaled_fourier hα hα2.le hx).symm

end StableBGWTailBounds
