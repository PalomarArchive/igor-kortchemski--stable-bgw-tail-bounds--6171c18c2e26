/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Proofs.StableDensityNegAuxTaylor
import BGW.StableTrees.Scalar.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gaussian limit at the stable saddle

Dominated convergence for the rescaled Fourier integral.
-/

public section

open Complex MeasureTheory Filter
open scoped Topology

namespace StableBGWTailBounds.StableDensityNeg

/-- The rescaled Fourier kernel at the saddle point. -/
@[expose] noncomputable def kernel (a L z : ℝ) : ℂ :=
  Complex.exp ((L : ℂ) * phase a (z / Real.sqrt L))

private theorem continuous_phase (a : ℝ) : Continuous (phase a) := by
  have hc : Continuous (fun v : ℝ => (1 + (v : ℂ) * I) ^ (a : ℂ)) := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    have h : (1 + (v : ℂ) * I) ∈ slitPlane := Or.inl (by simp [Complex.add_re, Complex.mul_re])
    exact (continuousAt_cpow_const h).comp (f := fun v : ℝ => 1 + (v : ℂ) * I)
      (by fun_prop)
  unfold phase
  fun_prop

private theorem continuous_kernel (a L : ℝ) : Continuous (kernel a L) := by
  unfold kernel
  have := continuous_phase a
  fun_prop

private noncomputable def rate (a : ℝ) : ℝ := kappa a * 2 ^ (a - 2)

private theorem rate_pos {a : ℝ} (ha : 1 < a) (ha2 : a < 2) : 0 < rate a :=
  mul_pos (kappa_pos ha ha2) (by positivity)

private noncomputable def majorant (a z : ℝ) : ℝ :=
  Real.exp (rate a) * Real.exp (-rate a * |z| ^ a)

private theorem integrable_majorant {a : ℝ} (ha : 1 < a) (ha2 : a < 2) :
    Integrable (majorant a) := by
  unfold majorant
  simpa only [Real.rpow_zero, one_mul, neg_mul] using
    (BGW.StableTrees.Scalar.integrable_rpow_abs_mul_exp_neg (s := 0)
      (by norm_num) (show 0 < a by linarith) (rate_pos ha ha2)).const_mul (Real.exp (rate a))

private theorem norm_kernel_le {a L : ℝ} (ha : 1 < a) (ha2 : a < 2) (hL : 1 ≤ L)
    (z : ℝ) : ‖kernel a L z‖ ≤ majorant a z := by
  have hL0 : 0 < L := by linarith
  have hs : 1 ≤ Real.sqrt L := by
    simpa using Real.sqrt_le_sqrt hL
  have hs0 : 0 < Real.sqrt L := by linarith
  have hsq : L * (z / Real.sqrt L) ^ 2 = z ^ 2 := by
    rw [div_pow, Real.sq_sqrt hL0.le]
    field_simp
  have hv : |z / Real.sqrt L| ≤ |z| := by
    rw [abs_div, abs_of_pos hs0]
    exact div_le_self (abs_nonneg _) hs
  have hp : (1 + |z|) ^ (a - 2) ≤ (1 + |z / Real.sqrt L|) ^ (a - 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hbound : ‖kernel a L z‖ ≤ Real.exp (-kappa a * z ^ 2 * (1 + |z|) ^ (a - 2)) := by
    rw [kernel, Complex.norm_exp, Complex.re_ofReal_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ L * (-kappa a * (z / Real.sqrt L) ^ 2 * (1 + |z / Real.sqrt L|) ^ (a - 2)) :=
        mul_le_mul_of_nonneg_left (phase_re_le ha ha2 _) hL0.le
      _ = -kappa a * z ^ 2 * (1 + |z / Real.sqrt L|) ^ (a - 2) := by
        linear_combination (-kappa a * (1 + |z / Real.sqrt L|) ^ (a - 2)) * hsq
      _ ≤ _ := mul_le_mul_of_nonpos_left hp
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (kappa_pos ha ha2).le) (sq_nonneg _))
  apply hbound.trans
  rw [majorant, ← Real.exp_add, Real.exp_le_exp]
  by_cases hz : 1 ≤ |z|
  · have hz0 : 0 < |z| := by linarith
    have hr : (2 * |z|) ^ (a - 2) ≤ (1 + |z|) ^ (a - 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hpow : z ^ 2 * |z| ^ (a - 2) = |z| ^ a := by
      rw [← sq_abs z, ← Real.rpow_natCast, ← Real.rpow_add hz0]
      push_cast
      congr 1
      ring
    calc
      _ ≤ -kappa a * z ^ 2 * (2 * |z|) ^ (a - 2) :=
        mul_le_mul_of_nonpos_left hr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (kappa_pos ha ha2).le) (sq_nonneg _))
      _ = -rate a * |z| ^ a := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _), rate, ← hpow]
        ring
      _ ≤ _ := by linarith [rate_pos ha ha2]
  · have hr : |z| ^ a ≤ 1 := Real.rpow_le_one (abs_nonneg _) (le_of_not_ge hz) (by linarith)
    have hneg : -kappa a * z ^ 2 * (1 + |z|) ^ (a - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (kappa_pos ha ha2).le) (sq_nonneg _))
        (by positivity)
    exact hneg.trans (by nlinarith [mul_le_mul_of_nonneg_left hr (rate_pos ha ha2).le])

/-- Integrability of the rescaled Fourier kernel for scales at least one. -/
theorem integrable_kernel {a L : ℝ} (ha : 1 < a) (ha2 : a < 2) (hL : 1 ≤ L) :
    Integrable (kernel a L) :=
  (integrable_majorant ha ha2).mono' (continuous_kernel a L).aestronglyMeasurable
    (Eventually.of_forall (norm_kernel_le ha ha2 hL))

private theorem tendsto_kernel (a z : ℝ) :
    Tendsto (fun L => kernel a L z) atTop
      (𝓝 (Complex.exp ((-(a * (a - 1) / 2) * z ^ 2 : ℝ) : ℂ))) := by
  have hs : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have hv : Tendsto (fun L : ℝ => z / Real.sqrt L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have h := ((continuous_remainder_integral a).tendsto 0).comp hv
  rw [remainder_integral_zero] at h
  have hc := (h.const_mul ((-(a * (a - 1) * z ^ 2) : ℝ) : ℂ)).cexp
  convert hc.congr' ?_ using 1
  · push_cast
    ring_nf
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hsq : L * (z / Real.sqrt L) ^ 2 = z ^ 2 := by
      rw [div_pow, Real.sq_sqrt hL.le]
      field_simp
    simp only [Function.comp_apply, kernel, phase_eq]
    congr 1
    push_cast
    have hsc := congrArg Complex.ofReal hsq
    push_cast at hsc
    linear_combination ((a : ℂ) * ((a : ℂ) - 1) *
      (∫ s in (0 : ℝ)..1, remainder a (z / Real.sqrt L) s)) * hsc

/-- The real part of the Fourier integral converges to the Gaussian mass. -/
theorem tendsto_integral_kernel_re {a : ℝ} (ha : 1 < a)
    (ha2 : a < 2) : Tendsto (fun L => (∫ z, kernel a L z).re) atTop
      (𝓝 (Real.sqrt (2 * Real.pi / (a * (a - 1))))) := by
  have h := tendsto_integral_filter_of_dominated_convergence (majorant a)
    (Eventually.of_forall fun L => (continuous_kernel a L).aestronglyMeasurable)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hL =>
      Eventually.of_forall (norm_kernel_le ha ha2 hL))
    (integrable_majorant ha ha2) (Eventually.of_forall (tendsto_kernel a))
  have hre := Complex.continuous_re.continuousAt.tendsto.comp h
  simp only [← Complex.ofReal_exp, integral_complex_ofReal,
    Complex.ofReal_re, integral_gaussian] at hre
  rw [show Real.pi / (a * (a - 1) / 2) = 2 * Real.pi / (a * (a - 1)) by
    have ha0 : a ≠ 0 := by linarith
    have ha1 : a - 1 ≠ 0 := by linarith
    field_simp
  ] at hre
  exact hre

end StableBGWTailBounds.StableDensityNeg
