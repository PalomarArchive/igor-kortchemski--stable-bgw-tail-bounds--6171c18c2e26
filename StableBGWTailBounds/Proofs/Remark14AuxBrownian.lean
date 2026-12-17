/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Proofs.Remark14AuxPath
import StableBGWTailBounds.Proofs.Theorem12
import BGW.StableTrees.BrownianIdentification
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The Gaussian case of Remark 14

The stable density at index two is Gaussian. The Theorem 12 integral is evaluated by the
substitutions `t = 1 / (1 + y²)`, inversion in `y`, and `z = y - y⁻¹`, followed by the Gaussian
integral. The standard Brownian excursion form follows by scaling.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set BGW BGW.StableTrees BGW.StableTrees.Scalar
open BGW.Skorokhod
open scoped Topology ENNReal unitInterval

namespace StableBGWTailBounds.Remark14

private noncomputable def rayleighKernel (a y : ℝ) : ℝ :=
  Real.exp (-a * (y - y⁻¹) ^ 2)

private lemma image_one_add_sq : (fun y : ℝ => 1 / (1 + y ^ 2)) '' Ioi 0 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : 0 < 1 + y ^ 2 := by positivity
    constructor
    · positivity
    · rw [div_lt_one hy']
      nlinarith [sq_pos_of_pos hy]
  · intro ht
    refine ⟨Real.sqrt ((1 - t) / t), Real.sqrt_pos.mpr (div_pos (sub_pos.mpr ht.2) ht.1), ?_⟩
    have hs := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ht.2.le) ht.1.le)
    rw [div_eq_iff (by positivity : (1 : ℝ) + Real.sqrt ((1 - t) / t) ^ 2 ≠ 0)]
    rw [hs]
    field_simp [ht.1.ne']
    ring

private lemma injective_one_add_sq : InjOn (fun y : ℝ => 1 / (1 + y ^ 2)) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  dsimp at hxy
  have hx' : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have hy' : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
  field_simp [hx', hy'] at hxy
  exact (sq_eq_sq₀ hx.le hy.le).mp (by nlinarith [hxy])

private lemma hasDerivWithinAt_one_add_sq (y : ℝ) :
    HasDerivWithinAt (fun x : ℝ => 1 / (1 + x ^ 2))
      (-(2 * y) / (1 + y ^ 2) ^ 2) (Ioi 0) y := by
  convert (((hasDerivAt_const y 1).add ((hasDerivAt_id y).pow 2)).inv
    (show (1 : ℝ) + y ^ 2 ≠ 0 by positivity)).hasDerivWithinAt using 1
  · funext x
    simp [one_div]
  · simp [id_eq]

private lemma image_inv_Ioi : (fun y : ℝ => y⁻¹) '' Ioi 0 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact inv_pos.mpr hx
  · intro hy
    exact ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩

private lemma image_sub_inv : (fun y : ℝ => y - y⁻¹) '' Ioi 0 = Set.univ := by
  ext z
  simp only [mem_image, mem_Ioi, mem_univ, iff_true]
  let y : ℝ := (z + Real.sqrt (z ^ 2 + 4)) / 2
  have hs : |z| < Real.sqrt (z ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith)
  have hy : 0 < y := by
    have hz : z < Real.sqrt (z ^ 2 + 4) := lt_of_le_of_lt (le_abs_self z) hs
    have hzneg : -z < Real.sqrt (z ^ 2 + 4) := lt_of_le_of_lt (neg_le_abs z) hs
    exact div_pos (by linarith) (by norm_num)
  refine ⟨y, hy, ?_⟩
  have hsquare := Real.sq_sqrt (show 0 ≤ z ^ 2 + 4 by positivity)
  have hquad : y ^ 2 - z * y - 1 = 0 := by
    dsimp [y]
    nlinarith [hsquare]
  field_simp [hy.ne']
  nlinarith [hquad]

private lemma injective_sub_inv : InjOn (fun y : ℝ => y - y⁻¹) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  dsimp at hxy
  field_simp [hx.ne', hy.ne'] at hxy
  nlinarith [mul_pos hx hy]

private lemma hasDerivWithinAt_sub_inv (y : ℝ) (hy : y ∈ Ioi 0) :
    HasDerivWithinAt (fun x : ℝ => x - x⁻¹) (1 + (y ^ 2)⁻¹) (Ioi 0) y := by
  convert ((hasDerivAt_id y).sub (hasDerivAt_inv hy.ne')).hasDerivWithinAt using 1
  · funext x
    rfl
  · ring

private lemma rayleighKernel_pos (a y : ℝ) : 0 < rayleighKernel a y := Real.exp_pos _

private lemma continuousOn_rayleighKernel (a : ℝ) : ContinuousOn (rayleighKernel a) (Ioi 0) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  unfold rayleighKernel
  fun_prop (disch := aesop)

private lemma integrableOn_rayleighKernel {a : ℝ} (ha : 0 < a) :
    IntegrableOn (rayleighKernel a) (Ioi 0) := by
  have hleft : IntegrableOn (rayleighKernel a) (Ioc 0 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (((continuousOn_rayleighKernel a).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (rayleighKernel_pos a y).le]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)
  have hgauss : Integrable (fun y : ℝ => Real.exp (-a * (y - 1) ^ 2)) := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right volume (-1)).integrable_comp_of_integrable
        (integrable_exp_neg_mul_sq ha)
  have hright : IntegrableOn (rayleighKernel a) (Ioi 1) := by
    refine hgauss.integrableOn.mono' (((continuousOn_rayleighKernel a).mono
      (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : (1 : ℝ) ≤ y := hy.le
    have hi : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1
    have hnonneg : 0 ≤ y - 1 := by linarith
    have hle : y - 1 ≤ y - y⁻¹ := by linarith
    rw [Real.norm_of_nonneg (rayleighKernel_pos a y).le]
    unfold rayleighKernel
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha.le)
    exact (sq_le_sq₀ hnonneg (by linarith : 0 ≤ y - y⁻¹)).mpr hle
  exact (Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)) ▸ hleft.union hright

private lemma integral_rayleighKernel_eq {a : ℝ} (ha : 0 < a) :
    2 * (∫ y in Ioi 0, rayleighKernel a y) = Real.sqrt (Real.pi / a) := by
  let K := rayleighKernel a
  have hKi : IntegrableOn K (Ioi 0) := integrableOn_rayleighKernel ha
  have hInv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y hy => (hasDerivAt_inv hy.ne').hasDerivWithinAt) inv_injective.injOn K
  rw [image_inv_Ioi] at hInv
  have hInvInt := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun y hy => (hasDerivAt_inv hy.ne').hasDerivWithinAt) inv_injective.injOn K)
  rw [image_inv_Ioi] at hInvInt
  have hInvPoint (y : ℝ) : |-(y ^ 2)⁻¹| • K y⁻¹ = (y ^ 2)⁻¹ * K y := by
    have hK : K y⁻¹ = K y := by
      dsimp [K, rayleighKernel]
      simp only [inv_inv]
      congr 2
      ring
    rw [hK, abs_neg, abs_inv, abs_of_nonneg (sq_nonneg y), smul_eq_mul]
  have hInvEq : (∫ y in Ioi 0, K y) = ∫ y in Ioi 0, (y ^ 2)⁻¹ * K y := by
    rw [hInv]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ => hInvPoint y
  have hWi : IntegrableOn (fun y => (y ^ 2)⁻¹ * K y) (Ioi 0) := by
    apply (hInvInt.mp hKi).congr_fun
    · exact fun y _ => hInvPoint y
    · exact measurableSet_Ioi
  have hZ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hasDerivWithinAt_sub_inv injective_sub_inv (fun z : ℝ => Real.exp (-a * z ^ 2))
  rw [image_sub_inv, Measure.restrict_univ] at hZ
  have hZPoint (y : ℝ) : |1 + (y ^ 2)⁻¹| • K y = (1 + (y ^ 2)⁻¹) * K y := by
    rw [abs_of_nonneg (by positivity), smul_eq_mul]
  have hWeight : (∫ y in Ioi 0, (1 + (y ^ 2)⁻¹) * K y) =
      ∫ z : ℝ, Real.exp (-a * z ^ 2) := by
    calc
      _ = ∫ y in Ioi 0, |1 + (y ^ 2)⁻¹| • K y :=
        setIntegral_congr_fun measurableSet_Ioi fun y _ => (hZPoint y).symm
      _ = _ := hZ.symm
  have hSum : (∫ y in Ioi 0, (1 + (y ^ 2)⁻¹) * K y) = 2 * ∫ y in Ioi 0, K y := by
    calc
      _ = ∫ y in Ioi 0, (K y + (y ^ 2)⁻¹ * K y) :=
        setIntegral_congr_fun measurableSet_Ioi fun y _ => by ring
      _ = (∫ y in Ioi 0, K y) + ∫ y in Ioi 0, (y ^ 2)⁻¹ * K y := integral_add hKi hWi
      _ = (∫ y in Ioi 0, K y) + ∫ y in Ioi 0, K y := by rw [← hInvEq]
      _ = _ := by ring
  change 2 * (∫ y in Ioi 0, K y) = _
  rw [← hSum, hWeight, integral_gaussian]

private lemma integral_exp_add_inv {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioi 0, Real.exp (-a * (y + y⁻¹) ^ 2)) =
      Real.exp (-4 * a) * Real.sqrt (Real.pi / a) / 2 := by
  have hpoint (y : ℝ) (hy : y ∈ Ioi 0) : Real.exp (-a * (y + y⁻¹) ^ 2) =
      Real.exp (-4 * a) * rayleighKernel a y := by
    unfold rayleighKernel
    rw [← Real.exp_add]
    congr 1
    field_simp [hy.ne']
    ring
  have hTwo := integral_rayleighKernel_eq ha
  calc
    (∫ y in Ioi 0, Real.exp (-a * (y + y⁻¹) ^ 2)) =
        ∫ y in Ioi 0, Real.exp (-4 * a) * rayleighKernel a y :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy => hpoint y hy
    _ = Real.exp (-4 * a) * ∫ y in Ioi 0, rayleighKernel a y := integral_const_mul _ _
    _ = Real.exp (-4 * a) * (Real.sqrt (Real.pi / a) / 2) := by
      congr 1
      linarith
    _ = _ := by ring

private noncomputable def timeIntegrand (u t : ℝ) : ℝ :=
  t ^ (-3 / 2 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ) *
    Real.exp (-u ^ 2 / (4 * t * (1 - t)))

private lemma timeIntegrand_recip {u y : ℝ} (hy : y ∈ Ioi 0) :
    |-(2 * y) / (1 + y ^ 2) ^ 2| • timeIntegrand u (1 / (1 + y ^ 2)) =
      2 * Real.exp (-(u ^ 2 / 4) * (y + y⁻¹) ^ 2) := by
  have hy0 : 0 < y := hy
  let q : ℝ := 1 + y ^ 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hR : 1 - 1 / q = y ^ 2 / q := by
    dsimp [q]
    field_simp [hy0.ne']
    ring
  have hsT : Real.sqrt (1 / q) = (Real.sqrt q)⁻¹ := by
    rw [one_div, Real.sqrt_inv]
  have hsR : Real.sqrt (1 - 1 / q) = y / Real.sqrt q := by
    rw [hR, Real.sqrt_div' _ hq.le, Real.sqrt_sq hy0.le]
  have hpow : (1 / q) ^ (-3 / 2 : ℝ) * (1 - 1 / q) ^ (-1 / 2 : ℝ) = q ^ 2 / y := by
    rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2) by ring, Real.rpow_neg (by positivity),
      Real.rpow_add (by positivity), Real.rpow_one,
      show (-1 / 2 : ℝ) = -(1 / 2) by ring,
      Real.rpow_neg (show 0 ≤ 1 - 1 / q by rw [hR]; positivity),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsT, hsR]
    field_simp [hy0.ne', hsq.ne', hq.ne']
    have hsquare := Real.sq_sqrt hq.le
    nlinarith [hsquare]
  have habs : |-(2 * y) / (1 + y ^ 2) ^ 2| = 2 * y / q ^ 2 := by
    dsimp [q]
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  have hexp : -u ^ 2 / (4 * (1 / q) * (1 - 1 / q)) =
      -(u ^ 2 / 4) * (y + y⁻¹) ^ 2 := by
    dsimp [q]
    field_simp [hy0.ne']
    ring
  rw [smul_eq_mul, habs]
  change _ * ((1 / q) ^ (-3 / 2 : ℝ) * (1 - 1 / q) ^ (-1 / 2 : ℝ) *
    Real.exp (-u ^ 2 / (4 * (1 / q) * (1 - 1 / q)))) = _
  rw [hpow, hexp]
  have hc : 2 * y / q ^ 2 * (q ^ 2 / y) = 2 := by
    field_simp [hy0.ne', hq.ne']
  calc
    _ = (2 * y / q ^ 2 * (q ^ 2 / y)) * Real.exp (-(u ^ 2 / 4) * (y + y⁻¹) ^ 2) := by ring
    _ = _ := by rw [hc]

private lemma integral_timeIntegrand {u : ℝ} (hu : 0 < u) :
    (∫ t in (0 : ℝ)..1, timeIntegrand u t) =
      2 * Real.exp (-(u ^ 2 / 4) * 4) * Real.sqrt (Real.pi / (u ^ 2 / 4)) / 2 := by
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y _ => hasDerivWithinAt_one_add_sq y) injective_one_add_sq (timeIntegrand u)
  rw [image_one_add_sq] at hchange
  have ha : 0 < u ^ 2 / 4 := by positivity
  calc
    (∫ t in (0 : ℝ)..1, timeIntegrand u t) = ∫ t in Ioo 0 1, timeIntegrand u t := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ = ∫ y in Ioi 0, |-(2 * y) / (1 + y ^ 2) ^ 2| •
        timeIntegrand u (1 / (1 + y ^ 2)) := hchange
    _ = ∫ y in Ioi 0, 2 * Real.exp (-(u ^ 2 / 4) * (y + y⁻¹) ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy => timeIntegrand_recip (u := u) hy
    _ = 2 * ∫ y in Ioi 0, Real.exp (-(u ^ 2 / 4) * (y + y⁻¹) ^ 2) := integral_const_mul _ _
    _ = _ := by rw [integral_exp_add_inv ha]; ring_nf

private lemma integral_timeIntegrand_eval {u : ℝ} (hu : 0 < u) :
    (∫ t in (0 : ℝ)..1, timeIntegrand u t) = 2 * Real.sqrt Real.pi / u * Real.exp (-u ^ 2) := by
  have hroot : Real.sqrt (Real.pi / (u ^ 2 / 4)) = 2 * Real.sqrt Real.pi / u := by
    rw [show Real.pi / (u ^ 2 / 4) = (2 * Real.sqrt Real.pi / u) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
      field_simp [hu.ne']
      ring]
    exact Real.sqrt_sq (by positivity)
  rw [integral_timeIntegrand hu, hroot]
  have hexp : -(u ^ 2 / 4) * 4 = -u ^ 2 := by ring
  rw [hexp]
  ring

private lemma stableDensity_two_explicit (x : ℝ) :
    stableDensity 2 x = (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 4) := by
  rw [BrownianIdentification.stableDensity_two]
  change (√(2 * Real.pi * (2 : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (2 : ℝ))) = _
  rw [show 2 * Real.pi * (2 : ℝ) = (2 : ℝ) ^ 2 * Real.pi by ring,
    Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  congr 2
  ring

private lemma abs_gamma_neg_half : |Real.Gamma (-1 / (2 : ℝ))| = 2 * Real.sqrt Real.pi := by
  have hG := Real.Gamma_add_one (show (-1 / (2 : ℝ)) ≠ 0 by norm_num)
  rw [show -1 / (2 : ℝ) + 1 = 1 / 2 by ring, Real.Gamma_one_half_eq] at hG
  have hG' : Real.Gamma (-1 / (2 : ℝ)) = -2 * Real.sqrt Real.pi := by
    nlinarith [Real.sqrt_pos.mpr Real.pi_pos]
  rw [hG', abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2 : ℝ) ≤ 0)
    (Real.sqrt_nonneg _))]
  ring

private lemma bridgeSupIntegrand_two {u t : ℝ} (hu : 0 < u) (ht : t ∈ Ioo 0 1) :
    (2 * Real.sqrt Real.pi) * u * bridgeSupIntegrand 2 u (1 - t) =
      u / (2 * Real.sqrt Real.pi) * timeIntegrand u t := by
  rw [bridgeSupIntegrand, stableDensity_two_explicit, stableDensity_two_explicit]
  unfold timeIntegrand
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  simp only [sub_sub_cancel]
  norm_num [← Real.sqrt_eq_rpow]
  rw [Real.rpow_neg ht0.le, Real.rpow_neg ht1.le, ← Real.sqrt_eq_rpow]
  let E₁ := Real.exp (-(u / Real.sqrt (1 - t)) ^ 2 / 4)
  let E₂ := Real.exp (-(u / Real.sqrt t) ^ 2 / 4)
  let K := 2 * Real.sqrt Real.pi * u * (t ^ (3 / 2 : ℝ))⁻¹ *
    (Real.sqrt (1 - t))⁻¹ * ((Real.sqrt Real.pi)⁻¹ * (1 / 2)) *
    ((Real.sqrt Real.pi)⁻¹ * (1 / 2))
  have hEE : E₁ * E₂ = Real.exp (-u ^ 2 / (4 * t * (1 - t))) := by
    dsimp [E₁, E₂]
    rw [← Real.exp_add, div_pow, div_pow, Real.sq_sqrt ht1.le, Real.sq_sqrt ht0.le]
    congr 1
    field_simp [ht0.ne', ht1.ne']
    ring
  calc
    _ = K * (E₁ * E₂) := by dsimp [K, E₁, E₂]; ring
    _ = K * Real.exp (-u ^ 2 / (4 * t * (1 - t))) := by rw [hEE]
    _ = _ := by
      dsimp [K]
      field_simp [ht0.ne', ht1.ne', hsp.ne', hu.ne']

/-- At stability index two, Theorem 12 evaluates to the Rayleigh tail for positive heights. -/
theorem bridgeSupTail_two_of_pos {u : ℝ} (hu : 0 < u) :
    bridgeSupTail 2 u = Real.exp (-u ^ 2) := by
  have hα : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by norm_num
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [(theorem12_proof hα hu).2, abs_gamma_neg_half]
  calc
    2 * Real.sqrt Real.pi * u * ∫ s in (0 : ℝ)..1, bridgeSupIntegrand 2 u s =
        2 * Real.sqrt Real.pi * u * ∫ t in (0 : ℝ)..1, bridgeSupIntegrand 2 u (1 - t) := by
      rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    _ = ∫ t in (0 : ℝ)..1, 2 * Real.sqrt Real.pi * u * bridgeSupIntegrand 2 u (1 - t) := by
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ t in (0 : ℝ)..1, u / (2 * Real.sqrt Real.pi) * timeIntegrand u t :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun _ ht => bridgeSupIntegrand_two hu ht
    _ = u / (2 * Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..1, timeIntegrand u t := by
      rw [intervalIntegral.integral_const_mul]
    _ = u / (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi / u * Real.exp (-u ^ 2)) := by
      rw [integral_timeIntegrand_eval hu]
    _ = _ := by field_simp [hu.ne', hsp.ne']

/-- The bridge supremum has tail one at height zero. -/
theorem bridgeSupTail_two_zero : bridgeSupTail 2 0 = 1 := by
  have hα : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by norm_num
  let μ := (stableBridgeLaw 2 : Measure (D 1 ℝ))
  have hset : {f : D 1 ℝ | 0 ≤ ⨆ s, f s} =ᵐ[μ] Set.univ := by
    filter_upwards [stableBridgeLaw_endpoints hα] with f hf
    apply propext
    simp only [Set.mem_univ, iff_true]
    calc
      0 = f 0 := hf.1.symm
      _ ≤ ⨆ s, f s := le_ciSup (isBounded_range f).bddAbove 0
  unfold bridgeSupTail
  rw [measureReal_congr hset]
  simp

/-- The Gaussian case of the bridge-supremum tail in Remark 14 (`rem:rayleigh`). -/
theorem bridgeSupTail_two {u : ℝ} (hu : 0 ≤ u) : bridgeSupTail 2 u = Real.exp (-u ^ 2) := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [bridgeSupTail_two_zero]
    norm_num
  · exact bridgeSupTail_two_of_pos hu

/-- The excursion at an independent uniform time has the same Gaussian tail as the bridge. -/
theorem excursionUniform_tail_two {u : ℝ} (hu : 0 ≤ u) :
    ((levyExcLaw 2 : Measure (D 1 ℝ)).prod (volume : Measure I)).real {p | u ≤ p.1 p.2} =
      Real.exp (-u ^ 2) := by
  have hα : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by norm_num
  have hmap := remark14_uniformPoint_proof hα
  have hm : MeasurableSet (Ici u) := measurableSet_Ici
  calc
    _ = (((levyExcLaw 2 : Measure (D 1 ℝ)).prod (volume : Measure I)).map
      (fun p => p.1 p.2)).real (Ici u) := (map_measureReal_apply measurable_eval₂ hm).symm
    _ = ((stableBridgeLaw 2 : Measure (D 1 ℝ)).map (fun f => ⨆ s, f s)).real (Ici u) := by rw [hmap]
    _ = bridgeSupTail 2 u := map_measureReal_apply
      (lipschitzWith_one_iSup zero_le_one).continuous.measurable hm
    _ = _ := bridgeSupTail_two hu

/-- The normalized stable excursion at index two is `√2` times the standard excursion. -/
theorem levyExcLaw_two_standard :
    (levyExcLaw 2 : Measure (D 1 ℝ)) =
      (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(I, ℝ)).map
        (fun e => ofContinuous (T := 1) (Real.sqrt 2 • e)) := by
  rw [BrownianIdentification.levyExcLaw_two,
    BGW.ContinuumTrees.StandardBrownianExcursion.law_eq_vervaatBridge]

/-- Twice the standard Brownian excursion at a uniform time has the Rayleigh tail. -/
theorem standardBrownianExcursion_rayleigh {x : ℝ} (hx : 0 ≤ x) :
    ((BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(I, ℝ)).prod
      (volume : Measure I)).real {p | x ≤ 2 * p.1 p.2} = Real.exp (-x ^ 2 / 2) := by
  let F : C(I, ℝ) → D 1 ℝ := fun e => ofContinuous (T := 1) (Real.sqrt 2 • e)
  let G : C(I, ℝ) × I → D 1 ℝ × I := Prod.map F id
  let P := (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(I, ℝ)).prod
    (volume : Measure I)
  let Q := (levyExcLaw 2 : Measure (D 1 ℝ)).prod (volume : Measure I)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hxu : 0 ≤ x / Real.sqrt 2 := div_nonneg hx hs.le
  have hF : Measurable F := BGW.ContinuumTrees.BrownianD.measurable_ofContinuous.comp
    (continuous_id.const_smul (Real.sqrt 2)).measurable
  have hG : Measurable G := hF.prodMap measurable_id
  have hprod : P.map G = Q := by
    rw [show Q = ((BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(I, ℝ)).map F).prod
      (volume : Measure I) from congrArg (fun μ => μ.prod (volume : Measure I)) levyExcLaw_two_standard]
    exact (Measure.map_prod_map _ _ hF measurable_id).symm.trans (by rw [Measure.map_id])
  have hm : MeasurableSet {p : D 1 ℝ × I | x / Real.sqrt 2 ≤ p.1 p.2} :=
    measurableSet_le measurable_const measurable_eval₂
  have hid (e : ℝ) : (Real.sqrt 2 * e) * Real.sqrt 2 = 2 * e := by
    calc
      _ = Real.sqrt 2 ^ 2 * e := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    P.real {p | x ≤ 2 * p.1 p.2} = (P.map G).real {p | x / Real.sqrt 2 ≤ p.1 p.2} := by
      rw [map_measureReal_apply hG hm]
      apply measureReal_congr
      filter_upwards [] with p
      apply propext
      change (x ≤ 2 * p.1 p.2) ↔ x / Real.sqrt 2 ≤ Real.sqrt 2 * p.1 p.2
      constructor <;> intro h
      · exact (div_le_iff₀ hs).mpr (hid (p.1 p.2) ▸ h)
      · exact hid (p.1 p.2) ▸ (div_le_iff₀ hs).mp h
    _ = Q.real {p | x / Real.sqrt 2 ≤ p.1 p.2} := by rw [hprod]
    _ = Real.exp (-(x / Real.sqrt 2) ^ 2) := excursionUniform_tail_two hxu
    _ = _ := by
      rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      ring

end StableBGWTailBounds.Remark14

namespace StableBGWTailBounds

/-- Remark 14 (`rem:rayleigh`), case `α = 2`: the excursion is `√2` times the normalized Brownian
excursion `e`, `2 e_U` has the Rayleigh law, and `X^exc_U` and the supremum of the bridge have
tail `exp(-u²)`. -/
theorem remark14_brownian_proof :
    (levyExcLaw 2 : Measure (D 1 ℝ)) =
        (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(I, ℝ)).map
          (fun e => ofContinuous (T := 1) (Real.sqrt 2 • e)) ∧
      (∀ x : ℝ, 0 ≤ x →
        ((BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(I, ℝ)).prod
          (volume : Measure I)).real {p | x ≤ 2 * p.1 p.2} = Real.exp (-x ^ 2 / 2)) ∧
      ∀ u : ℝ, 0 ≤ u →
        ((levyExcLaw 2 : Measure (D 1 ℝ)).prod (volume : Measure I)).real {p | u ≤ p.1 p.2} =
            Real.exp (-u ^ 2) ∧
          bridgeSupTail 2 u = Real.exp (-u ^ 2) := by
  exact ⟨Remark14.levyExcLaw_two_standard,
    fun _ hx => Remark14.standardBrownianExcursion_rayleigh hx,
    fun _ hu => ⟨Remark14.excursionUniform_tail_two hu, Remark14.bridgeSupTail_two hu⟩⟩

end StableBGWTailBounds

