/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs
import BGW.StableTrees.Scalar.Density
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Integrable Fourier remainder for Corollary 13

Subtracting the leading gamma kernel gives an absolutely integrable derivative.
-/

public section

open Complex MeasureTheory Set Filter BGW.StableTrees
open scoped Topology

namespace StableBGWTailBounds
namespace StableDensityPos

/-- The phase of the characteristic exponent on the positive half-line. -/
@[expose] noncomputable def phase (a : ℝ) : ℂ :=
  Complex.exp ((↑(-(Real.pi * a / 2)) : ℂ) * I)

/-- A real power times a stretched exponential, on the positive half-line. -/
@[expose] noncomputable def weightedExp (p : ℝ) (A : ℂ) (s t : ℝ) : ℂ :=
  (↑(t ^ s) : ℂ) * Complex.exp (A * (↑(t ^ p) : ℂ))

private theorem norm_weightedExp (p : ℝ) (A : ℂ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖weightedExp p A s t‖ = t ^ s * Real.exp (A.re * t ^ p) := by
  rw [weightedExp, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.le _), Complex.mul_re]
  simp

private theorem measurable_weightedExp (p : ℝ) (A : ℂ) (s : ℝ) :
    Measurable (weightedExp p A s) := by
  unfold weightedExp
  fun_prop

/-- Absolute integrability of a power times a decaying stretched exponential. -/
theorem integrable_weightedExp {p : ℝ} {A : ℂ} {s : ℝ}
    (hp : 0 < p) (hA : A.re < 0) (hs : -1 < s) :
    IntegrableOn (weightedExp p A s) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow hs hp (neg_pos.mpr hA)
  refine h.mono' (measurable_weightedExp p A s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_weightedExp p A s ht, neg_neg]

private theorem integrable_weightedExp_tail {p : ℝ} {A : ℂ}
    (hp : 0 < p) (hA : A.re < 0) (s : ℝ) :
    IntegrableOn (weightedExp p A s) (Ioi 1) := by
  have h := ((integrable_weightedExp hp hA (s := max s 0) (by
    linarith [le_max_right s 0])).mono_set (Ioi_subset_Ioi zero_le_one)).norm
  refine h.mono' (measurable_weightedExp p A s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [norm_weightedExp p A s ht0, norm_weightedExp p A (max s 0) ht0]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le ht.le (le_max_left _ _)) (Real.exp_pos _).le

/-- Polynomial factors preserve stretched exponential decay at infinity. -/
theorem tendsto_weightedExp_top {p : ℝ} {A : ℂ} (hp : 0 < p) (hA : A.re < 0) (s : ℝ) :
    Tendsto (weightedExp p A s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / p) (-A.re)
    (neg_pos.mpr hA)).comp (tendsto_rpow_atTop hp)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, neg_neg, norm_weightedExp p A s ht]
  rw [← Real.rpow_mul ht.le, mul_div_cancel₀ _ hp.ne']

/-- A positive power forces the weighted exponential to vanish at the right endpoint of zero. -/
theorem tendsto_weightedExp_zero {p : ℝ} {A : ℂ} {s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    Tendsto (weightedExp p A s) (𝓝[>] 0) (𝓝 0) := by
  have hpow (r : ℝ) (hr : 0 < r) :
      Tendsto (fun t : ℝ => (↑(t ^ r) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hr.le)).continuousAt
      |>.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))
    change Tendsto (fun t : ℝ => (↑(t ^ r) : ℂ)) (𝓝[>] 0) (𝓝 (↑((0 : ℝ) ^ r) : ℂ)) at h
    simpa [Real.zero_rpow hr.ne'] using h
  unfold weightedExp
  simpa using (hpow s hs).mul ((hpow p hp).const_mul A).cexp

/-- Differentiation of a weighted stretched exponential on the open half-line. -/
theorem hasDerivAt_weightedExp (p : ℝ) (A : ℂ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (weightedExp p A s)
      ((s : ℂ) * weightedExp p A (s - 1) t +
        (p : ℂ) * A * weightedExp p A (s + p - 1) t) t := by
  have hpow (r : ℝ) := (Real.hasDerivAt_rpow_const (p := r) (Or.inl ht.ne')).ofReal_comp
  unfold weightedExp
  convert (hpow s).mul (((hpow p).const_mul A).cexp) using 1
  push_cast
  rw [show s + p - 1 = s + (p - 1) by ring,
    Real.rpow_add ht]
  push_cast
  ring

private noncomputable def difference (p : ℝ) (A : ℂ) (s t : ℝ) : ℂ :=
  weightedExp p A s t - weightedExp 1 (-1) s t

private theorem norm_difference_le {p : ℝ} {A : ℂ} (hp : 1 ≤ p) (hA : ‖A‖ ≤ 1) (s : ℝ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖difference p A s t‖ ≤ 4 * t ^ (s + 1) := by
  have htp : t ^ p ≤ t := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1 hp
  have hn : ‖A * (↑(t ^ p) : ℂ)‖ ≤ t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) hA).trans htp
  have hn' : ‖-(t : ℂ)‖ = t := by simp [Complex.norm_real, abs_of_pos ht]
  have h₁ := Complex.norm_exp_sub_one_le (hn.trans ht1)
  have h₂ := Complex.norm_exp_sub_one_le (hn'.trans_le ht1)
  have hsub : ‖Complex.exp (A * (↑(t ^ p) : ℂ)) - Complex.exp (-(t : ℂ))‖ ≤ 4 * t := by
    rw [← sub_sub_sub_cancel_right (Complex.exp (A * (↑(t ^ p) : ℂ))) (Complex.exp (-(t : ℂ))) 1]
    refine (norm_sub_le _ _).trans ?_
    rw [hn'] at h₂
    linarith
  rw [difference, weightedExp, weightedExp, Real.rpow_one, neg_one_mul, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _),
    Real.rpow_add ht, Real.rpow_one]
  calc
    _ ≤ t ^ s * (4 * t) := mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg ht.le _)
    _ = _ := by ring

private theorem integrable_difference {p : ℝ} {A : ℂ} {s : ℝ}
    (hp : 1 ≤ p) (hA : A.re < 0) (hAn : ‖A‖ ≤ 1) (hs : -2 < s) :
    IntegrableOn (difference p A s) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  refine IntegrableOn.union ?_ ((integrable_weightedExp_tail (by linarith) hA s).sub
    (integrable_weightedExp_tail one_pos (by simp) s))
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := s + 1)
    (t := 1) one_pos).2 (by linarith)
  refine (h.const_mul 4).mono'
    ((measurable_weightedExp p A s).sub (measurable_weightedExp 1 (-1) s)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact norm_difference_le hp hAn s ht.1 ht.2.le

private theorem tendsto_difference_zero {p : ℝ} {A : ℂ} {s : ℝ}
    (hp : 1 ≤ p) (hAn : ‖A‖ ≤ 1) (hs : -1 < s) :
    Tendsto (difference p A s) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t : ℝ => 4 * t ^ (s + 1)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
      with t (ht : 0 < t) (ht1 : t < 1)
    exact norm_difference_le hp hAn s ht ht1.le
  · have hpos : 0 < s + 1 := by linarith
    have h := (Real.continuous_rpow_const hpos.le).continuousAt
      |>.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    change Tendsto (fun t : ℝ => t ^ (s + 1)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (s + 1))) at h
    simpa [Real.zero_rpow hpos.ne'] using h.const_mul (4 : ℝ)

private theorem hasDerivAt_difference (p : ℝ) (A : ℂ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (difference p A s)
      ((s : ℂ) * difference p A (s - 1) t +
        (p : ℂ) * A * weightedExp p A (s + p - 1) t + weightedExp 1 (-1) s t) t := by
  unfold difference
  convert (hasDerivAt_weightedExp p A s ht).sub (hasDerivAt_weightedExp 1 (-1) s ht) using 1
  rw [show s + 1 - 1 = s by ring]
  simp only [Complex.ofReal_one]
  ring

/-- The coefficient of the singular term of the second derivative. -/
@[expose] noncomputable def gammaCoeff (a : ℝ) : ℂ := (a : ℂ) * ((a : ℂ) - 1) * phase a

private noncomputable def secondCoeff (a : ℝ) : ℂ := ((a : ℂ) * phase a) ^ 2

/-- The second derivative after subtracting its singular gamma kernel. -/
noncomputable def remainder (a t : ℝ) : ℂ :=
  gammaCoeff a * difference a (phase a) (a - 2) t +
    secondCoeff a * weightedExp a (phase a) (2 * a - 2) t

/-- The derivative of the gamma-subtracted second derivative on the positive half-line. -/
noncomputable def remainderDeriv (a t : ℝ) : ℂ :=
  gammaCoeff a * (((a : ℂ) - 2) * difference a (phase a) (a - 3) t +
    (a : ℂ) * phase a * weightedExp a (phase a) (2 * a - 3) t +
    weightedExp 1 (-1) (a - 2) t) +
  secondCoeff a * ((↑(2 * a - 2) : ℂ) * weightedExp a (phase a) (2 * a - 3) t +
    (a : ℂ) * phase a * weightedExp a (phase a) (3 * a - 3) t)

private theorem norm_phase (a : ℝ) : ‖phase a‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

/-- The characteristic exponent has strictly negative real part on the positive half-line. -/
theorem phase_re_neg {a : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) : (phase a).re < 0 := by
  rw [phase, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  exact Scalar.cos_pi_mul_div_two_neg ⟨ha, ha2⟩

/-- The second derivative separates into the gamma kernel and the integrable remainder. -/
theorem second_eq_kernel_add_remainder (a t : ℝ) :
    gammaCoeff a * weightedExp a (phase a) (a - 2) t +
      ((a : ℂ) * phase a) ^ 2 * weightedExp a (phase a) (2 * a - 2) t =
    gammaCoeff a * weightedExp 1 (-1) (a - 2) t + remainder a t := by
  unfold remainder difference secondCoeff
  ring

/-- The explicit derivative of the remainder. -/
theorem hasDerivAt_remainder (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (remainder a) (remainderDeriv a t) t := by
  unfold remainder remainderDeriv
  convert ((hasDerivAt_difference a (phase a) (a - 2) ht).const_mul (gammaCoeff a)).add
    ((hasDerivAt_weightedExp a (phase a) (2 * a - 2) ht).const_mul (secondCoeff a)) using 1
  simp only [Complex.ofReal_sub, Complex.ofReal_ofNat,
    show a - 2 - 1 = a - 3 by ring, show a - 2 + a - 1 = 2 * a - 3 by ring,
    show 2 * a - 2 - 1 = 2 * a - 3 by ring, show 2 * a - 2 + a - 1 = 3 * a - 3 by ring]

/-- The gamma-subtracted second derivative is absolutely integrable. -/
theorem integrable_remainder {a : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) :
    IntegrableOn (remainder a) (Ioi 0) := by
  have hA := phase_re_neg ha ha2
  exact ((integrable_difference ha.le hA (norm_phase a).le (by linarith)).const_mul _).add
    ((integrable_weightedExp (by linarith) hA (by linarith)).const_mul _)

/-- Subtraction of the gamma kernel makes the third derivative absolutely integrable. -/
theorem integrable_remainderDeriv {a : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) :
    IntegrableOn (remainderDeriv a) (Ioi 0) := by
  have hA := phase_re_neg ha ha2
  have hdiff := integrable_difference ha.le hA (norm_phase a).le
    (s := a - 3) (by linarith)
  have hpow := integrable_weightedExp (by linarith : 0 < a) hA
    (s := 2 * a - 3) (by linarith)
  have hkernel := integrable_weightedExp one_pos (A := -1) (by simp)
    (s := a - 2) (by linarith)
  have hpow' := integrable_weightedExp (by linarith : 0 < a) hA
    (s := 3 * a - 3) (by linarith)
  exact ((((hdiff.const_mul _).add (hpow.const_mul _)).add hkernel).const_mul _).add
    (((hpow.const_mul _).add (hpow'.const_mul _)).const_mul _)

/-- The gamma-subtracted second derivative vanishes as the argument decreases to zero. -/
theorem tendsto_remainder_zero {a : ℝ} (ha : 1 < a) :
    Tendsto (remainder a) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_difference_zero ha.le (norm_phase a).le (s := a - 2) (by linarith)
  have h' := tendsto_weightedExp_zero (A := phase a) (by linarith : 0 < a)
    (s := 2 * a - 2) (by linarith)
  unfold remainder
  simpa using (h.const_mul (gammaCoeff a)).add (h'.const_mul (secondCoeff a))

/-- The gamma-subtracted second derivative decays at infinity. -/
theorem tendsto_remainder_top {a : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) :
    Tendsto (remainder a) atTop (𝓝 0) := by
  have h := tendsto_weightedExp_top (by linarith : 0 < a) (phase_re_neg ha ha2)
  have h' := tendsto_weightedExp_top one_pos (A := -1) (by simp)
  unfold remainder difference
  simpa using
    (((h (a - 2)).sub (h' (a - 2))).const_mul (gammaCoeff a)).add
      ((h (2 * a - 2)).const_mul (secondCoeff a))

end StableDensityPos
end StableBGWTailBounds
