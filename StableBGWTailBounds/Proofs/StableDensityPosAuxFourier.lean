/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs
public import StableBGWTailBounds.Proofs.StableDensityPosAuxRemainder
import BGW.StableTrees.Scalar.Analytic
import BGW.StableTrees.Scalar.Density
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Half-line Fourier integration for Corollary 13

Two integrations by parts isolate the gamma kernel. A third gives a bound for the remainder.
-/

public section

open Complex MeasureTheory Set Filter BGW.StableTrees
open scoped Topology

namespace StableBGWTailBounds
namespace StableDensityPos

private noncomputable def wave (x t : ℝ) : ℂ :=
  Complex.exp (-((t : ℂ) * x * I))

private theorem norm_wave (x t : ℝ) : ‖wave x t‖ = 1 :=
  Scalar.norm_cexp_neg_mul_I t x

private theorem continuous_wave (x : ℝ) : Continuous (wave x) := by
  unfold wave
  fun_prop

private theorem hasDerivAt_wave (x t : ℝ) :
    HasDerivAt (wave x) (-((x : ℂ) * I) * wave x t) t := by
  have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
    exact (hasDerivAt_id' t).ofReal_comp
  unfold wave
  simpa only [one_mul, Pi.neg_apply, mul_comm (Complex.exp _)] using
    ((hid.mul_const (x : ℂ)).mul_const I).neg.cexp

/-- The positive half-line Fourier integral in the stable density normalization. -/
noncomputable def halfFourier (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), u t * wave x t

private theorem integrable_mul_wave {u : ℝ → ℂ} (hu : IntegrableOn u (Ioi 0)) (x : ℝ) :
    IntegrableOn (fun t => u t * wave x t) (Ioi 0) :=
  hu.mul_bdd (continuous_wave x).aestronglyMeasurable (Eventually.of_forall fun t => (norm_wave x t).le)

private theorem halfFourier_ibp {u u' : ℝ → ℂ} {c : ℂ}
    (hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t)
    (hi : IntegrableOn u (Ioi 0)) (hi' : IntegrableOn u' (Ioi 0))
    (hzero : Tendsto u (𝓝[>] 0) (𝓝 c)) (htop : Tendsto u atTop (𝓝 0)) (x : ℝ) :
    ((x : ℂ) * I) * halfFourier u x = c + halfFourier u' x := by
  have hz : Tendsto (u * wave x) (𝓝[>] 0) (𝓝 c) := by
    have hw := (continuous_wave x).continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    change Tendsto (wave x) (𝓝[>] 0) (𝓝 (wave x 0)) at hw
    simpa [wave, Pi.mul_def] using hzero.mul hw
  have ht : Tendsto (u * wave x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at htop ⊢
    simpa only [Pi.mul_def, norm_mul, norm_wave, mul_one] using htop
  have hiw : IntegrableOn (u * fun t => -((x : ℂ) * I) * wave x t) (Ioi 0) := by
    refine ((integrable_mul_wave hi x).const_mul (-((x : ℂ) * I))).congr (Eventually.of_forall ?_)
    intro t
    simp only [Pi.mul_apply]
    ring
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu (fun t _ => hasDerivAt_wave x t)
    hiw (integrable_mul_wave hi' x) hz ht
  simp_rw [show ∀ t, u t * (-((x : ℂ) * I) * wave x t) =
    -((x : ℂ) * I) * (u t * wave x t) by intro t; ring, integral_const_mul] at h
  unfold halfFourier
  linear_combination -h

private theorem stableDensity_eq_halfFourier {a : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) (x : ℝ) :
    Scalar.stableDensity a x = (halfFourier (weightedExp a (phase a) 0) x).re / Real.pi := by
  let f : ℝ → ℂ := fun t => Scalar.stableCF a t * wave x t
  have hf : Integrable f := Scalar.integrable_stableCF_mul_cexp ⟨ha, ha2⟩ x
  have hneg : ∫ t in Iic (0 : ℝ), f t =
      (starRingEnd ℂ) (∫ t in Ioi (0 : ℝ), f t) := by
    have h := integral_comp_neg_Ioi (0 : ℝ) f
    rw [neg_zero] at h
    rw [← integral_conj, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hw : wave x (-t) = (starRingEnd ℂ) (wave x t) := by
      unfold wave
      rw [← Complex.exp_conj]
      push_cast
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    dsimp only [f]
    rw [Scalar.stableCF_neg (by linarith) t, hw, map_mul]
  have hpos : ∫ t in Ioi (0 : ℝ), f t = halfFourier (weightedExp a (phase a) 0) x := by
    unfold halfFourier
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [f, Scalar.stableCF, Scalar.neg_mul_I_cpow_of_pos ht, weightedExp, Real.rpow_zero,
      Complex.ofReal_one, one_mul, phase, mul_comm (↑(t ^ a) : ℂ)]
  unfold Scalar.stableDensity
  change 1 / (2 * Real.pi) * (∫ t, f t).re = _
  rw [← integral_add_compl measurableSet_Ioi hf, compl_Ioi, hneg, add_re, conj_re, hpos]
  ring

private noncomputable def firstDeriv (a t : ℝ) : ℂ :=
  ((a : ℂ) * phase a) * weightedExp a (phase a) (a - 1) t

private noncomputable def secondDeriv (a t : ℝ) : ℂ :=
  gammaCoeff a * weightedExp a (phase a) (a - 2) t +
    ((a : ℂ) * phase a) ^ 2 * weightedExp a (phase a) (2 * a - 2) t

private theorem hasDerivAt_firstDeriv (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (firstDeriv a) (secondDeriv a t) t := by
  unfold firstDeriv secondDeriv gammaCoeff
  convert (hasDerivAt_weightedExp a (phase a) (a - 1) ht).const_mul ((a : ℂ) * phase a) using 1
  push_cast
  rw [show a - 1 - 1 = a - 2 by ring, show a - 1 + a - 1 = 2 * a - 2 by ring]
  ring

private theorem secondDeriv_representation {a : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) (x : ℝ) :
    ((x : ℂ) * I) ^ 2 * halfFourier (weightedExp a (phase a) 0) x =
      (x : ℂ) * I + halfFourier (secondDeriv a) x := by
  have hA := phase_re_neg ha ha2
  have ha0 : 0 < a := by linarith
  have hderiv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (weightedExp a (phase a) 0) (firstDeriv a t) t := by
    simpa [firstDeriv] using hasDerivAt_weightedExp a (phase a) 0 ht
  have h₀ := integrable_weightedExp ha0 hA (s := 0) (by norm_num)
  have h₁ : IntegrableOn (firstDeriv a) (Ioi 0) :=
    (integrable_weightedExp ha0 hA (s := a - 1) (by linarith)).const_mul _
  have h₂ : IntegrableOn (secondDeriv a) (Ioi 0) :=
    ((integrable_weightedExp ha0 hA (s := a - 2) (by linarith)).const_mul _).add
      ((integrable_weightedExp ha0 hA (s := 2 * a - 2) (by linarith)).const_mul _)
  have h₀zero : Tendsto (weightedExp a (phase a) 0) (𝓝[>] 0) (𝓝 1) := by
    have h := ((Real.continuous_rpow_const ha0.le).continuousAt (x := (0 : ℝ))).continuousWithinAt
      (s := Ioi (0 : ℝ))
    change Tendsto (fun t : ℝ => t ^ a) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ a)) at h
    rw [Real.zero_rpow ha0.ne'] at h
    unfold weightedExp
    simpa using (h.ofReal.const_mul (phase a)).cexp
  have h₁zero : Tendsto (firstDeriv a) (𝓝[>] 0) (𝓝 0) := by
    unfold firstDeriv
    simpa using (tendsto_weightedExp_zero ha0 (A := phase a) (s := a - 1)
      (by linarith)).const_mul ((a : ℂ) * phase a)
  have h₁top : Tendsto (firstDeriv a) atTop (𝓝 0) := by
    unfold firstDeriv
    simpa using (tendsto_weightedExp_top ha0 hA (a - 1)).const_mul ((a : ℂ) * phase a)
  have h := halfFourier_ibp hderiv h₀ h₁ h₀zero (tendsto_weightedExp_top ha0 hA 0) x
  have h' := halfFourier_ibp (fun t ht => hasDerivAt_firstDeriv a (t := t) ht)
    h₁ h₂ h₁zero h₁top x
  rw [sq, mul_assoc, h, mul_add, mul_one, h', zero_add]

/-- The complex Laplace transform of the gamma kernel on the positive half-line. -/
theorem integral_gamma_kernel {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), (↑(t ^ (h - 1)) : ℂ) * Complex.exp (-z * (t : ℂ)) =
      (Real.Gamma h : ℂ) * z ^ (-(h : ℂ)) := by
  let g : ℝ → ℂ := fun y => Complex.exp (-z * (↑(y ^ (1 / h)) : ℂ))
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) hh
  have heq : ∀ t ∈ Ioi (0 : ℝ), (h * t ^ (h - 1)) • g (t ^ h) =
      (h : ℂ) * ((↑(t ^ (h - 1)) : ℂ) * Complex.exp (-z * (t : ℂ))) := by
    intro t (ht : 0 < t)
    simp only [g, ← Real.rpow_mul ht.le, one_div, mul_inv_cancel₀ hh.ne', Real.rpow_one,
      Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul] at hsub
  have hg := Scalar.integral_cexp_neg_mul_rpow (one_div_pos.mpr hh) hz
  rw [one_div_div, div_one, Real.Gamma_add_one hh.ne', Complex.ofReal_mul] at hg
  rw [hg] at hsub
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne') (hsub.trans (mul_assoc _ _ _))

private theorem halfFourier_gamma_kernel {a : ℝ} (ha : 1 < a) (x : ℝ) :
    halfFourier (weightedExp 1 (-1) (a - 2)) x =
      (Real.Gamma (a - 1) : ℂ) * (1 + (x : ℂ) * I) ^ (-(↑(a - 1) : ℂ)) := by
  rw [← integral_gamma_kernel (h := a - 1) (by linarith)
    (z := 1 + (x : ℂ) * I) (by simp [Complex.add_re, Complex.mul_re])]
  unfold halfFourier
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [weightedExp, Real.rpow_one, wave, mul_assoc, ← Complex.exp_add,
    show a - 1 - 1 = a - 2 by ring]
  congr 2
  ring

private theorem halfFourier_second {a : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) (x : ℝ) :
    halfFourier (secondDeriv a) x =
      gammaCoeff a * (Real.Gamma (a - 1) : ℂ) *
        (1 + (x : ℂ) * I) ^ (-(↑(a - 1) : ℂ)) + halfFourier (remainder a) x := by
  have hi := integrable_weightedExp one_pos (A := -1) (by simp)
    (s := a - 2) (by linarith)
  have h := integral_add ((integrable_mul_wave hi x).const_mul (gammaCoeff a))
    (integrable_mul_wave (integrable_remainder ha ha2) x)
  rw [mul_assoc, ← halfFourier_gamma_kernel ha x]
  unfold halfFourier
  rw [← integral_const_mul, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold secondDeriv
  rw [second_eq_kernel_add_remainder]
  ring

/-- After scaling the density, only the gamma term and the subtracted remainder contribute. -/
theorem stableDensity_scaled_fourier {a x : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) (hx : 0 < x) :
    x ^ (a + 1) * Scalar.stableDensity a x =
      -(gammaCoeff a * (Real.Gamma (a - 1) : ℂ) *
        ((↑(x ^ (a - 1)) : ℂ) * (1 + (x : ℂ) * I) ^ (-(↑(a - 1) : ℂ))) +
        (↑(x ^ (a - 1)) : ℂ) * halfFourier (remainder a) x).re / Real.pi := by
  have hq : ((x : ℂ) * I) ^ 2 = (↑(-(x ^ 2)) : ℂ) := by
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  have h := congrArg Complex.re (secondDeriv_representation ha ha2 x)
  have hqre : ((x : ℂ) * I).re = 0 := by simp [Complex.mul_re]
  rw [hq, Complex.re_ofReal_mul, Complex.add_re, hqre, zero_add, halfFourier_second ha ha2] at h
  rw [stableDensity_eq_halfFourier ha ha2, show a + 1 = (a - 1) + 2 by ring,
    Real.rpow_add hx, Real.rpow_two, ← mul_div_assoc, mul_assoc, ← neg_neg (x ^ 2),
    neg_mul, h]
  rw [mul_neg, ← Complex.re_ofReal_mul]
  apply congrArg (fun z : ℂ => -z.re / Real.pi)
  ring

/-- The gamma-subtracted Fourier integral has an inverse-frequency bound. -/
theorem norm_halfFourier_remainder_le {a x : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) (hx : 0 < x) :
    ‖halfFourier (remainder a) x‖ ≤ (∫ t in Ioi (0 : ℝ), ‖remainderDeriv a t‖) / x := by
  have h := halfFourier_ibp (fun t ht => hasDerivAt_remainder a (t := t) ht)
    (integrable_remainder ha ha2) (integrable_remainderDeriv ha ha2)
    (tendsto_remainder_zero ha) (tendsto_remainder_top ha ha2) x
  rw [zero_add] at h
  apply (le_div_iff₀ hx).2
  have hl := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun t => remainderDeriv a t * wave x t)
  simp_rw [norm_mul, norm_wave, mul_one] at hl
  change ‖halfFourier (remainderDeriv a) x‖ ≤ _ at hl
  rw [← h, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.le] at hl
  simpa only [mul_comm] using hl

end StableDensityPos
end StableBGWTailBounds
