/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs
import StableBGWTailBounds.Proofs.BridgeLaplaceAuxLaplace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotics of the stable-bridge supremum integral

Uniform density replacement, the elementary Laplace equivalent and the constant in Corollary 13
(label `cor:Xbr`).
-/

public section

open MeasureTheory Filter Set BGW.StableTrees
open scoped Topology Real

namespace StableBGWTailBounds.BridgeLaplace

/-- Uniform two-sided bounds on interval integrals give asymptotic equivalence. -/
theorem isEquivalent_intervalIntegral_of_eventually_sandwich {f g : ℝ → ℝ → ℝ}
    (hf : ∀ᶠ u in atTop, IntervalIntegrable (f u) volume 0 1)
    (hg : ∀ᶠ u in atTop, IntervalIntegrable (g u) volume 0 1)
    (hg0 : ∀ᶠ u in atTop, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g u s)
    (hsand : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ s ∈ Ioo (0 : ℝ) 1,
      (1 - ε) * g u s ≤ f u s ∧ f u s ≤ (1 + ε) * g u s) :
    Asymptotics.IsEquivalent atTop
      (fun u => ∫ s in (0 : ℝ)..1, f u s) (fun u => ∫ s in (0 : ℝ)..1, g u s) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hf, hg, hg0, hsand c hc] with u hfu hgu hg0u hsu
  change ‖(∫ s in (0 : ℝ)..1, f u s) - ∫ s in (0 : ℝ)..1, g u s‖ ≤ _
  rw [← intervalIntegral.integral_sub hfu hgu]
  have hnorm : ∀ᵐ s : ℝ, s ∈ Ioc (0 : ℝ) 1 → ‖f u s - g u s‖ ≤ c * g u s := by
    rw [← ae_restrict_iff' measurableSet_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with s hs
    have hgs := hg0u s ⟨hs.1.le, hs.2.le⟩
    obtain ⟨hlo, hhi⟩ := hsu s hs
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  calc
    ‖∫ s in (0 : ℝ)..1, f u s - g u s‖ ≤ ∫ s in (0 : ℝ)..1, c * g u s :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one hnorm (hgu.const_mul c)
    _ = c * ∫ s in (0 : ℝ)..1, g u s := by rw [intervalIntegral.integral_const_mul]
    _ = c * ‖∫ s in (0 : ℝ)..1, g u s‖ := by
      rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun s hs =>
        hg0u s hs)]

private noncomputable def negativeDensityModel (α x : ℝ) : ℝ :=
  α ^ (-1 / (2 * (α - 1))) / Real.sqrt (2 * Real.pi * (α - 1)) *
    x ^ ((2 - α) / (2 * (α - 1))) *
    Real.exp (-((α - 1) * α ^ (-α / (α - 1)) * x ^ (α / (α - 1))))

private theorem eventually_positive_density_bounds {α A δ : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    (hpos : Tendsto (fun x : ℝ => x ^ (α + 1) * Scalar.stableDensity α x) atTop (𝓝 A)) :
    ∀ᶠ x in atTop,
      (1 - δ) * A * x ^ (-1 - α) ≤ Scalar.stableDensity α x ∧
      Scalar.stableDensity α x ≤ (1 + δ) * A * x ^ (-1 - α) := by
  have hlo : (1 - δ) * A < A := by nlinarith
  have hhi : A < (1 + δ) * A := by nlinarith
  filter_upwards [hpos.eventually (Ioi_mem_nhds hlo), hpos.eventually (Iio_mem_nhds hhi),
    eventually_ge_atTop (1 : ℝ)] with x hxlo hxhi hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hxpow : 0 < x ^ (α + 1) := Real.rpow_pos_of_pos hxpos _
  have hxneg : x ^ (-1 - α) = (x ^ (α + 1))⁻¹ := by
    rw [show -1 - α = -(α + 1) by ring, Real.rpow_neg hxpos.le]
  constructor
  · rw [hxneg, ← div_eq_mul_inv, div_le_iff₀ hxpow]
    nlinarith only [hxlo.le]
  · rw [hxneg, ← div_eq_mul_inv, le_div_iff₀ hxpow]
    nlinarith only [hxhi.le]

private theorem eventually_negative_density_bounds {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ)
    (hneg : Asymptotics.IsEquivalent atTop (fun x : ℝ => Scalar.stableDensity α (-x))
      (negativeDensityModel α)) :
    ∀ᶠ x in atTop,
      (1 - δ) * negativeDensityModel α x ≤ Scalar.stableDensity α (-x) ∧
      Scalar.stableDensity α (-x) ≤ (1 + δ) * negativeDensityModel α x := by
  have hmodel : ∀ᶠ x in atTop, 0 < negativeDensityModel α x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    have hβ : 0 < α - 1 := sub_pos.mpr hα
    unfold negativeDensityModel
    positivity
  have hratio : Tendsto (fun x => Scalar.stableDensity α (-x) / negativeDensityModel α x)
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (hmodel.mono fun x hx => hx.ne')).mp hneg
  have hlo : 1 - δ < (1 : ℝ) := by linarith
  have hhi : (1 : ℝ) < 1 + δ := by linarith
  filter_upwards [hratio.eventually (Ioi_mem_nhds hlo), hratio.eventually (Iio_mem_nhds hhi),
    hmodel] with x hxlo hxhi hx
  exact ⟨(le_div_iff₀ hx).mp hxlo.le, (div_le_iff₀ hx).mp hxhi.le⟩

private noncomputable def bridgeDensityModel (α u s : ℝ) : ℝ :=
  1 / (s ^ (1 / α) * (1 - s) ^ (1 + 1 / α)) *
    ((1 / Real.Gamma (-α)) * (u / s ^ (1 / α)) ^ (-1 - α)) *
    negativeDensityModel α (u / (1 - s) ^ (1 / α))

private theorem negativeDensityModel_nonneg {α x : ℝ} (hα : 1 < α) (hx : 0 ≤ x) :
    0 ≤ negativeDensityModel α x := by
  have hβ : 0 < α - 1 := sub_pos.mpr hα
  unfold negativeDensityModel
  positivity

private theorem bridgeDensityModel_nonneg {α u s : ℝ} (hα : 1 < α) (hΓ : 0 < Real.Gamma (-α))
    (hu : 0 ≤ u) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ bridgeDensityModel α u s := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hspow : 0 ≤ s ^ (1 / α) := Real.rpow_nonneg hs.1 _
  have hqpow : 0 ≤ (1 - s) ^ (1 / α) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
  have hu1 : 0 ≤ u / s ^ (1 / α) := div_nonneg hu hspow
  have hu2 : 0 ≤ u / (1 - s) ^ (1 / α) := div_nonneg hu hqpow
  unfold bridgeDensityModel
  have hmodel := negativeDensityModel_nonneg hα hu2
  have hA : 0 ≤ 1 / Real.Gamma (-α) := (div_pos zero_lt_one hΓ).le
  have hpref : 0 ≤ 1 / (s ^ (1 / α) * (1 - s) ^ (1 + 1 / α)) := by
    exact one_div_nonneg.mpr (mul_nonneg hspow (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
  have hp : 0 ≤ (1 / Real.Gamma (-α)) * (u / s ^ (1 / α)) ^ (-1 - α) :=
    mul_nonneg hA (Real.rpow_nonneg hu1 _)
  exact mul_nonneg (mul_nonneg hpref hp) hmodel

private theorem le_scaled_density_argument {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) (ht1 : t ≤ 1) :
    u ≤ u / t := by
  apply (le_div_iff₀ ht).2
  calc
    u * t ≤ u * 1 := mul_le_mul_of_nonneg_left ht1 hu
    _ = u := mul_one u

private theorem eventually_bridgeDensity_sandwich_sq {α δ : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hΓ : 0 < Real.Gamma (-α)) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hpos : Tendsto (fun x : ℝ => x ^ (α + 1) * Scalar.stableDensity α x) atTop
      (𝓝 (1 / Real.Gamma (-α))))
    (hneg : Asymptotics.IsEquivalent atTop (fun x : ℝ => Scalar.stableDensity α (-x))
      (negativeDensityModel α)) :
    ∀ᶠ u in atTop, ∀ s ∈ Ioo (0 : ℝ) 1,
      (1 - δ) ^ 2 * bridgeDensityModel α u s ≤ bridgeSupIntegrand α u s ∧
      bridgeSupIntegrand α u s ≤ (1 + δ) ^ 2 * bridgeDensityModel α u s := by
  have hA : 0 < 1 / Real.Gamma (-α) := div_pos zero_lt_one hΓ
  obtain ⟨Up, hUp⟩ := eventually_atTop.1 (eventually_positive_density_bounds hδ hA hpos)
  obtain ⟨Un, hUn⟩ := eventually_atTop.1 (eventually_negative_density_bounds hα hδ hneg)
  filter_upwards [eventually_ge_atTop (max 1 (max Up Un))] with u hu
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 ≤ u := zero_le_one.trans hu1
  have hu' : max Up Un ≤ u := (le_max_right _ _).trans hu
  have huUp : Up ≤ u := (le_max_left _ _).trans hu'
  have huUn : Un ≤ u := (le_max_right _ _).trans hu'
  intro s hs
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have hq0 : 0 < 1 - s := sub_pos.mpr hs1
  have hq1 : 1 - s ≤ 1 := by linarith
  have hspos : 0 < s ^ (1 / α) := Real.rpow_pos_of_pos hs0 _
  have hqpos : 0 < (1 - s) ^ (1 / α) := Real.rpow_pos_of_pos hq0 _
  have hspow1 : s ^ (1 / α) ≤ 1 := Real.rpow_le_one hs0.le hs1.le (by positivity)
  have hqpow1 : (1 - s) ^ (1 / α) ≤ 1 :=
    Real.rpow_le_one hq0.le hq1 (by positivity)
  have hxu : u ≤ u / s ^ (1 / α) := le_scaled_density_argument hu0 hspos hspow1
  have hyu : u ≤ u / (1 - s) ^ (1 / α) := le_scaled_density_argument hu0 hqpos hqpow1
  obtain ⟨hpl, hpu⟩ := hUp _ (huUp.trans hxu)
  obtain ⟨hnl, hnu⟩ := hUn _ (huUn.trans hyu)
  have hP : 0 < 1 / (s ^ (1 / α) * (1 - s) ^ (1 + 1 / α)) := by positivity
  have hpm : 0 ≤ (1 / Real.Gamma (-α)) * (u / s ^ (1 / α)) ^ (-1 - α) := by positivity
  have hnm : 0 ≤ negativeDensityModel α (u / (1 - s) ^ (1 / α)) :=
    negativeDensityModel_nonneg hα (div_nonneg hu0 hqpos.le)
  have hdp : 0 ≤ Scalar.stableDensity α (u / s ^ (1 / α)) :=
    BGW.StableTrees.stableDensity_nonneg ⟨hα, hα2.le⟩ _
  have hdn : 0 ≤ Scalar.stableDensity α (-(u / (1 - s) ^ (1 / α))) :=
    BGW.StableTrees.stableDensity_nonneg ⟨hα, hα2.le⟩ _
  unfold bridgeDensityModel bridgeSupIntegrand
  constructor
  · calc
      (1 - δ) ^ 2 * (1 / (s ^ (1 / α) * (1 - s) ^ (1 + 1 / α)) *
          (1 / Real.Gamma (-α) * (u / s ^ (1 / α)) ^ (-1 - α)) *
          negativeDensityModel α (u / (1 - s) ^ (1 / α))) =
        1 / (s ^ (1 / α) * (1 - s) ^ (1 + 1 / α)) *
          ((1 - δ) * (1 / Real.Gamma (-α) * (u / s ^ (1 / α)) ^ (-1 - α))) *
          ((1 - δ) * negativeDensityModel α (u / (1 - s) ^ (1 / α))) := by ring
      _ ≤ _ := by
        gcongr
        simpa only [mul_assoc] using hpl
  · calc
      1 / (s ^ (1 / α) * (1 - s) ^ (1 + 1 / α)) *
          Scalar.stableDensity α (u / s ^ (1 / α)) *
          Scalar.stableDensity α (-(u / (1 - s) ^ (1 / α))) ≤
        1 / (s ^ (1 / α) * (1 - s) ^ (1 + 1 / α)) *
          ((1 + δ) * (1 / Real.Gamma (-α) * (u / s ^ (1 / α)) ^ (-1 - α))) *
          ((1 + δ) * negativeDensityModel α (u / (1 - s) ^ (1 / α))) := by
        gcongr
        simpa only [mul_assoc] using hpu
      _ = _ := by ring

private theorem eventually_bridgeDensity_sandwich {α c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hΓ : 0 < Real.Gamma (-α)) (hc : 0 < c)
    (hpos : Tendsto (fun x : ℝ => x ^ (α + 1) * Scalar.stableDensity α x) atTop
      (𝓝 (1 / Real.Gamma (-α))))
    (hneg : Asymptotics.IsEquivalent atTop (fun x : ℝ => Scalar.stableDensity α (-x))
      (negativeDensityModel α)) :
    ∀ᶠ u in atTop, ∀ s ∈ Ioo (0 : ℝ) 1,
      (1 - c) * bridgeDensityModel α u s ≤ bridgeSupIntegrand α u s ∧
      bridgeSupIntegrand α u s ≤ (1 + c) * bridgeDensityModel α u s := by
  let δ := min (c / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδc : δ ≤ c / 4 := min_le_left _ _
  have hδh : δ ≤ 1 / 2 := min_le_right _ _
  have hδ0 : 0 ≤ δ := hδ.le
  filter_upwards [eventually_bridgeDensity_sandwich_sq hα hα2 hΓ hδ hδ1 hpos hneg,
    eventually_ge_atTop (1 : ℝ)] with u hu hu1 s hs
  have hu0 : 0 ≤ u := zero_le_one.trans hu1
  obtain ⟨hlo, hhi⟩ := hu s hs
  constructor
  · apply le_trans _ hlo
    have hnonneg : 0 ≤ bridgeDensityModel α u s :=
      bridgeDensityModel_nonneg hα hΓ hu0 ⟨hs.1.le, hs.2.le⟩
    gcongr
    nlinarith [sq_nonneg δ]
  · apply le_trans hhi
    have hnonneg : 0 ≤ bridgeDensityModel α u s :=
      bridgeDensityModel_nonneg hα hΓ hu0 ⟨hs.1.le, hs.2.le⟩
    gcongr
    nlinarith [sq_nonneg δ]

private theorem bridge_positive_factor_eq {α A u s : ℝ} (hα : 0 < α) (hu : 0 ≤ u)
    (hs : 0 < s) :
    1 / (s ^ (1 / α) * (1 - s) ^ (1 + 1 / α)) * (A * (u / s ^ (1 / α)) ^ (-1 - α)) =
      A * u ^ (-1 - α) * s * ((1 - s) ^ (1 + 1 / α))⁻¹ := by
  let t := s ^ (1 / α)
  have hst : t = s ^ (1 / α) := rfl
  have htpos : 0 < t := Real.rpow_pos_of_pos hs _
  have hta : t ^ α = s := by
    rw [hst, ← Real.rpow_mul hs.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have ht : (t ^ (-1 - α))⁻¹ / t = s := by
    rw [show -1 - α = -(1 + α) by ring, Real.rpow_neg htpos.le, inv_inv,
      show 1 + α = α + 1 by ring, Real.rpow_add_one htpos.ne']
    calc
      t ^ α * t / t = t ^ α := by field_simp [htpos.ne']
      _ = s := hta
  rw [← hst, Real.div_rpow hu htpos.le]
  rw [one_div (t * (1 - s) ^ (1 + 1 / α))]
  simp only [mul_inv]
  calc
    (t⁻¹ * ((1 - s) ^ (1 + 1 / α))⁻¹) * (A * (u ^ (-1 - α) / (t ^ (-1 - α)))) =
        A * u ^ (-1 - α) * ((t ^ (-1 - α))⁻¹ / t) * ((1 - s) ^ (1 + 1 / α))⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [ht]

private theorem negativeDensityModel_scaled {α u s : ℝ} (hu : 0 ≤ u) (_hs : 0 < s) (hs1 : s < 1) :
    negativeDensityModel α (u / (1 - s) ^ (1 / α)) =
      α ^ (-1 / (2 * (α - 1))) / Real.sqrt (2 * Real.pi * (α - 1)) * u ^ ((2 - α) / (2 * (α - 1))) *
        (((1 - s) ^ (1 / α)) ^ ((2 - α) / (2 * (α - 1))))⁻¹ *
        Real.exp (-((α - 1) * α ^ (-α / (α - 1)) * u ^ (α / (α - 1)) *
          (((1 - s) ^ (1 / α)) ^ (α / (α - 1)))⁻¹)) := by
  have hq : 0 ≤ (1 - s) ^ (1 / α) := (Real.rpow_pos_of_pos (sub_pos.mpr hs1) _).le
  unfold negativeDensityModel
  rw [Real.div_rpow hu hq, Real.div_rpow hu hq]
  simp only [div_eq_mul_inv]
  ring_nf

private theorem bridge_negative_power_eq {α s : ℝ} (hα : 1 < α) (_hs : 0 < s) (hs1 : s < 1) :
    ((1 - s) ^ (1 + 1 / α))⁻¹ *
        (((1 - s) ^ (1 / α)) ^ ((2 - α) / (2 * (α - 1))))⁻¹ =
      (1 - s) ^ (-(1 + 1 / (2 * (α - 1)))) := by
  have hq : 0 < 1 - s := sub_pos.mpr hs1
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 0 < α - 1 := sub_pos.mpr hα
  rw [← Real.rpow_mul hq.le, ← Real.rpow_neg hq.le, ← Real.rpow_neg hq.le,
    ← Real.rpow_add hq]
  congr 1
  field_simp [hα0.ne', hβ.ne']
  ring

private theorem bridge_exponential_power_eq {α s : ℝ} (hα : 1 < α) (hs1 : s < 1) :
    (((1 - s) ^ (1 / α)) ^ (α / (α - 1)))⁻¹ = (1 - s) ^ (-(1 / (α - 1))) := by
  have hq : 0 < 1 - s := sub_pos.mpr hs1
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 0 < α - 1 := sub_pos.mpr hα
  rw [← Real.rpow_mul hq.le, ← Real.rpow_neg hq.le]
  congr 1
  field_simp [hα0.ne', hβ.ne']

private noncomputable def bridgeLaplaceScale (α u : ℝ) : ℝ :=
  (1 / Real.Gamma (-α)) *
    (α ^ (-1 / (2 * (α - 1))) / Real.sqrt (2 * Real.pi * (α - 1))) *
    u ^ ((2 - α) / (2 * (α - 1)) - 1 - α)

private noncomputable def bridgeLaplaceParameter (α u : ℝ) : ℝ :=
  (α - 1) * α ^ (-α / (α - 1)) * u ^ (α / (α - 1))

private theorem bridgeDensityModel_eq_laplace {α u s : ℝ} (hα : 1 < α)
    (_hΓ : 0 < Real.Gamma (-α)) (hu : 0 < u) (hs : s ∈ Ioo (0 : ℝ) 1) :
    bridgeDensityModel α u s = bridgeLaplaceScale α u *
      (s * (1 - s) ^ (-(1 + 1 / (2 * (α - 1)))) *
        Real.exp (-bridgeLaplaceParameter α u * (1 - s) ^ (-(1 / (α - 1))))) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  unfold bridgeDensityModel
  rw [bridge_positive_factor_eq hα0 hu.le hs.1, negativeDensityModel_scaled hu.le hs.1 hs.2]
  calc
    _ = (1 / Real.Gamma (-α)) *
        (α ^ (-1 / (2 * (α - 1))) / Real.sqrt (2 * Real.pi * (α - 1))) *
        u ^ (-1 - α) * u ^ ((2 - α) / (2 * (α - 1))) * s *
        (((1 - s) ^ (1 + 1 / α))⁻¹ *
          (((1 - s) ^ (1 / α)) ^ ((2 - α) / (2 * (α - 1))))⁻¹) *
        Real.exp (-((α - 1) * α ^ (-α / (α - 1)) * u ^ (α / (α - 1)) *
          (((1 - s) ^ (1 / α)) ^ (α / (α - 1)))⁻¹)) := by ring
    _ = bridgeLaplaceScale α u *
        (s * (1 - s) ^ (-(1 + 1 / (2 * (α - 1)))) *
          Real.exp (-bridgeLaplaceParameter α u * (1 - s) ^ (-(1 / (α - 1))))) := by
      rw [bridge_negative_power_eq hα hs.1 hs.2, bridge_exponential_power_eq hα hs.2]
      unfold bridgeLaplaceScale bridgeLaplaceParameter
      rw [show (2 - α) / (2 * (α - 1)) - 1 - α =
        (2 - α) / (2 * (α - 1)) + (-1 - α) by ring, Real.rpow_add hu]
      ring_nf

private theorem tendsto_bridgeLaplaceParameter {α : ℝ} (hα : 1 < α) :
    Tendsto (bridgeLaplaceParameter α) atTop atTop := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 0 < α - 1 := sub_pos.mpr hα
  have hp : 0 < α / (α - 1) := div_pos hα0 hβ
  have hc : 0 < (α - 1) * α ^ (-α / (α - 1)) := mul_pos hβ (Real.rpow_pos_of_pos hα0 _)
  exact (_root_.tendsto_rpow_atTop hp).const_mul_atTop hc

private theorem eventually_bridgeDensityModel_intervalIntegrable {α : ℝ} (hα : 1 < α)
    (hΓ : 0 < Real.Gamma (-α)) :
    ∀ᶠ u in atTop, IntervalIntegrable (bridgeDensityModel α u) volume 0 1 := by
  have hr : 0 < 1 / (α - 1) := one_div_pos.mpr (sub_pos.mpr hα)
  have hm : 0 < 1 + 1 / (2 * (α - 1)) := by positivity
  have hbase := (eventually_intervalIntegrable_laplaceIntegrand hr hm)
  filter_upwards [(tendsto_bridgeLaplaceParameter hα).eventually hbase,
    eventually_gt_atTop 0] with u hi hu
  have hscale := hi.const_mul (bridgeLaplaceScale α u)
  apply hscale.congr_uIoo
  intro s hs
  rw [uIoo_of_le zero_le_one] at hs
  exact (bridgeDensityModel_eq_laplace hα hΓ hu hs).symm

private noncomputable def laplaceEquivalent (r L : ℝ) : ℝ :=
  1 / (r ^ 2 * L ^ 2 * Real.exp L)

private theorem isEquivalent_laplaceIntegral {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    Asymptotics.IsEquivalent atTop
      (fun L => ∫ s in (0 : ℝ)..1,
        s * (1 - s) ^ (-m) * Real.exp (-L * (1 - s) ^ (-r)))
      (laplaceEquivalent r) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hone : r ^ 2 * (1 / r ^ 2) = 1 := by field_simp [hr.ne']
  have hlim : Tendsto (fun L : ℝ => r ^ 2 * (L ^ 2 * Real.exp L *
      ∫ s in (0 : ℝ)..1, s * (1 - s) ^ (-m) * Real.exp (-L * (1 - s) ^ (-r))))
      atTop (𝓝 1) := by
    convert (tendsto_scaled_laplace_integral hr hm).const_mul (r ^ 2) using 1
    rw [hone]
  apply Tendsto.congr' _ hlim
  filter_upwards [eventually_gt_atTop 0] with L hL
  unfold laplaceEquivalent
  simp only [Pi.div_apply]
  field_simp [hr.ne', hL.ne', Real.exp_ne_zero]

private noncomputable def bridgeAsymptoticModel (α u : ℝ) : ℝ :=
  bridgeLaplaceScale α u * laplaceEquivalent (1 / (α - 1)) (bridgeLaplaceParameter α u)

private theorem isEquivalent_bridgeDensityModel {α : ℝ} (hα : 1 < α)
    (hΓ : 0 < Real.Gamma (-α)) :
    Asymptotics.IsEquivalent atTop
      (fun u => ∫ s in (0 : ℝ)..1, bridgeDensityModel α u s) (bridgeAsymptoticModel α) := by
  have hr : 0 < 1 / (α - 1) := one_div_pos.mpr (sub_pos.mpr hα)
  have hm : 0 < 1 + 1 / (2 * (α - 1)) := by positivity
  have hcomp := (isEquivalent_laplaceIntegral hr hm).comp_tendsto (tendsto_bridgeLaplaceParameter hα)
  have hmul := (Asymptotics.IsEquivalent.refl (l := atTop) (u := bridgeLaplaceScale α)).mul hcomp
  apply hmul.congr_left
  filter_upwards [eventually_gt_atTop 0] with u hu
  symm
  calc
    (∫ s in (0 : ℝ)..1, bridgeDensityModel α u s) =
        ∫ s in (0 : ℝ)..1, bridgeLaplaceScale α u *
          (s * (1 - s) ^ (-(1 + 1 / (2 * (α - 1)))) *
            Real.exp (-bridgeLaplaceParameter α u * (1 - s) ^ (-(1 / (α - 1))))) := by
      apply intervalIntegral.integral_congr_uIoo
      intro s hs
      rw [uIoo_of_le zero_le_one] at hs
      exact bridgeDensityModel_eq_laplace hα hΓ hu hs
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      rfl

private theorem isEquivalent_bridgeSupIntegrand {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hΓ : 0 < Real.Gamma (-α))
    (hpos : Tendsto (fun x : ℝ => x ^ (α + 1) * Scalar.stableDensity α x) atTop
      (𝓝 (1 / Real.Gamma (-α))))
    (hneg : Asymptotics.IsEquivalent atTop (fun x : ℝ => Scalar.stableDensity α (-x))
      (negativeDensityModel α))
    (hint : ∀ u : ℝ, 0 < u → IntervalIntegrable (bridgeSupIntegrand α u) volume 0 1) :
    Asymptotics.IsEquivalent atTop
      (fun u => ∫ s in (0 : ℝ)..1, bridgeSupIntegrand α u s)
      (fun u => ∫ s in (0 : ℝ)..1, bridgeDensityModel α u s) := by
  apply isEquivalent_intervalIntegral_of_eventually_sandwich
  · filter_upwards [eventually_gt_atTop 0] with u hu
    exact hint u hu
  · exact eventually_bridgeDensityModel_intervalIntegrable hα hΓ
  · filter_upwards [eventually_ge_atTop 0] with u hu s hs
    exact bridgeDensityModel_nonneg hα hΓ hu hs
  · intro c hc
    filter_upwards [eventually_bridgeDensity_sandwich hα hα2 hΓ hc hpos hneg] with u hu s hs
    exact hu s hs

private theorem isEquivalent_bridgeSupIntegral_model {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hΓ : 0 < Real.Gamma (-α))
    (hpos : Tendsto (fun x : ℝ => x ^ (α + 1) * Scalar.stableDensity α x) atTop
      (𝓝 (1 / Real.Gamma (-α))))
    (hneg : Asymptotics.IsEquivalent atTop (fun x : ℝ => Scalar.stableDensity α (-x))
      (negativeDensityModel α))
    (hint : ∀ u : ℝ, 0 < u → IntervalIntegrable (bridgeSupIntegrand α u) volume 0 1) :
    Asymptotics.IsEquivalent atTop
      (fun u => ∫ s in (0 : ℝ)..1, bridgeSupIntegrand α u s) (bridgeAsymptoticModel α) :=
  (isEquivalent_bridgeSupIntegrand hα hα2 hΓ hpos hneg hint).trans
    (isEquivalent_bridgeDensityModel hα hΓ)

private theorem laplaceEquivalent_eq_exp (r L : ℝ) :
    laplaceEquivalent r L = (r ^ 2 * L ^ 2)⁻¹ * Real.exp (-L) := by
  unfold laplaceEquivalent
  rw [Real.exp_neg]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem bridgeAsymptoticModel_normalized {α u : ℝ} (hα : 1 < α) (hu : 0 < u) :
    |Real.Gamma (-1 / α)| * u * bridgeAsymptoticModel α u = bridgeSupEquivalent α u := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 0 < α - 1 := sub_pos.mpr hα
  have hupow : (u ^ (α / (α - 1))) ^ 2 = u ^ ((α / (α - 1)) * (2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num
  have hLpow : (((α - 1) * α ^ (-α / (α - 1))) * u ^ (α / (α - 1))) ^ 2 =
      ((α - 1) * α ^ (-α / (α - 1))) ^ 2 * u ^ ((α / (α - 1)) * (2 : ℝ)) := by
    rw [mul_pow, hupow]
  have huPower : u * u ^ ((2 - α) / (2 * (α - 1)) - 1 - α) *
      (u ^ ((α / (α - 1)) * (2 : ℝ)))⁻¹ =
      u ^ (-((2 + α) * (2 * α - 1) / (2 * (α - 1)))) := by
    calc
      u * u ^ ((2 - α) / (2 * (α - 1)) - 1 - α) *
          (u ^ ((α / (α - 1)) * (2 : ℝ)))⁻¹ =
          u ^ ((1 : ℝ) + ((2 - α) / (2 * (α - 1)) - 1 - α)) *
          (u ^ ((α / (α - 1)) * (2 : ℝ)))⁻¹ := by
        rw [Real.rpow_add hu, Real.rpow_one]
      _ = u ^ (((1 : ℝ) + ((2 - α) / (2 * (α - 1)) - 1 - α)) -
          (α / (α - 1)) * (2 : ℝ)) := by
        rw [Real.rpow_sub hu, div_eq_mul_inv]
        rfl
      _ = _ := by
        congr 1
        field_simp [hβ.ne']
        ring
  have hαpow : (α ^ (-α / (α - 1))) ^ 2 = α ^ ((-α / (α - 1)) * (2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le]
    norm_num
  have hrc : (1 / (α - 1)) ^ 2 * ((α - 1) * α ^ (-α / (α - 1))) ^ 2 =
      α ^ (-((α / (α - 1)) * (2 : ℝ))) := by
    rw [mul_pow, hαpow]
    rw [show (-α / (α - 1)) * (2 : ℝ) = -((α / (α - 1)) * (2 : ℝ)) by ring]
    field_simp [hβ.ne']
  have hrcInv : ((1 / (α - 1)) ^ 2 * ((α - 1) * α ^ (-α / (α - 1))) ^ 2)⁻¹ =
      α ^ ((α / (α - 1)) * (2 : ℝ)) := by
    rw [hrc, ← Real.rpow_neg hα0.le]
    congr 1
    ring
  have hαPower : α ^ (-1 / (2 * (α - 1))) * α ^ ((α / (α - 1)) * (2 : ℝ)) =
      α ^ ((4 * α - 1) / (2 * α - 2)) := by
    rw [← Real.rpow_add hα0]
    congr 1
    field_simp [hβ.ne']
    ring
  unfold bridgeAsymptoticModel bridgeLaplaceScale
  rw [laplaceEquivalent_eq_exp]
  unfold bridgeLaplaceParameter
  rw [hLpow]
  calc
    _ = (|Real.Gamma (-1 / α)| * (1 / Real.Gamma (-α)) *
        (α ^ (-1 / (2 * (α - 1))) / Real.sqrt (2 * Real.pi * (α - 1)))) *
        (u * u ^ ((2 - α) / (2 * (α - 1)) - 1 - α) *
          (u ^ ((α / (α - 1)) * (2 : ℝ)))⁻¹) *
        ((1 / (α - 1)) ^ 2 * ((α - 1) * α ^ (-α / (α - 1))) ^ 2)⁻¹ *
        Real.exp (-((α - 1) * α ^ (-α / (α - 1)) * u ^ (α / (α - 1)))) := by
      simp only [mul_inv]
      ring
    _ = (|Real.Gamma (-1 / α)| * (1 / Real.Gamma (-α))) *
        ((α ^ (-1 / (2 * (α - 1))) * α ^ ((α / (α - 1)) * (2 : ℝ))) /
          Real.sqrt (2 * Real.pi * (α - 1))) *
        u ^ (-((2 + α) * (2 * α - 1) / (2 * (α - 1)))) *
        Real.exp (-((α - 1) * α ^ (-α / (α - 1)) * u ^ (α / (α - 1)))) := by
      rw [huPower, hrcInv]
      ring
    _ = bridgeSupEquivalent α u := by
      rw [hαPower]
      unfold bridgeSupEquivalent
      ring

end StableBGWTailBounds.BridgeLaplace

namespace StableBGWTailBounds

/-- Corollary 13 (`cor:Xbr`), conditional on the two stable-density asymptotics and
integrability. -/
theorem bridgeSup_isEquivalent_of {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hΓ : 0 < Real.Gamma (-α))
    (hpos : Tendsto (fun x : ℝ => x ^ (α + 1) * Scalar.stableDensity α x) atTop
      (𝓝 (1 / Real.Gamma (-α))))
    (hneg : Asymptotics.IsEquivalent atTop (fun x : ℝ => Scalar.stableDensity α (-x))
      (fun x => α ^ (-1 / (2 * (α - 1))) / Real.sqrt (2 * Real.pi * (α - 1)) *
        x ^ ((2 - α) / (2 * (α - 1))) *
        Real.exp (-((α - 1) * α ^ (-α / (α - 1)) * x ^ (α / (α - 1))))))
    (hint : ∀ u : ℝ, 0 < u → IntervalIntegrable (bridgeSupIntegrand α u) volume 0 1) :
    Asymptotics.IsEquivalent atTop
      (fun u => |Real.Gamma (-1 / α)| * u * ∫ s in (0 : ℝ)..1, bridgeSupIntegrand α u s)
      (bridgeSupEquivalent α) := by
  have h := (Asymptotics.IsEquivalent.refl
    (l := atTop) (u := fun u : ℝ => |Real.Gamma (-1 / α)| * u)).mul
      (BridgeLaplace.isEquivalent_bridgeSupIntegral_model hα hα2 hΓ hpos hneg hint)
  apply h.congr_right
  filter_upwards [eventually_gt_atTop 0] with u hu
  exact BridgeLaplace.bridgeAsymptoticModel_normalized hα hu

end StableBGWTailBounds
