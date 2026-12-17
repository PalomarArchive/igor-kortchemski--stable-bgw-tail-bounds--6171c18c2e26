/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Proofs.Theorem12AuxPrefix
import BGW.StableTrees.StableBridgeMinimum
import BGW.StableTrees.BridgeProjectiveOpen
import BGW.StableTrees.Scalar.StableDensityBounds
import BGW.StableTrees.ExcursionLifetime

/-!
# Proof of Theorem 12

The probability of a weak minimum on a strict bridge prefix is computed using first passage
and Kendall's density. Bridge reversal and exhaustion by prefixes give the supremum law.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set BGW BGW.StableTrees BGW.StableTrees.Scalar
open BGW.Skorokhod
open scoped ENNReal NNReal unitInterval Topology

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

namespace Theorem12

private theorem kernel_nonneg (hα : 1 < α ∧ α ≤ 2) {u t : ℝ} (hu : 0 ≤ u)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ qKernel α t u * stableDensityAt α (1 - t) u :=
  mul_nonneg (qKernel_nonneg hα ht.1 hu) (stableDensityAt_nonneg hα (sub_pos.mpr ht.2) u)

/-- The product of Kendall's density and the return density is integrable on the full
time interval in Theorem 12 (`thm:Xbr`). -/
theorem integrableOn_bridgeKernel (hα : 1 < α ∧ α ≤ 2) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t => qKernel α t u * stableDensityAt α (1 - t) u) (Ioo 0 1) := by
  let x : ℝ≥0 := ⟨u, hu.le⟩
  have hx : 0 < x := hu
  have hq : Measurable (fun t : ℝ => qKernel α t u) :=
    (measurable_qKernel α).comp (measurable_id.prodMk measurable_const)
  have hp : Measurable (fun t : ℝ => stableDensityAt α (1 - t) u) :=
    (measurable_transitionDensity hα).comp
      ((measurable_const.sub measurable_id).prodMk measurable_const)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => qKernel α t u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact qKernel_nonneg hα ht hu.le
  have hqi : IntegrableOn (fun t => qKernel α t u) (Ioi 0) := by
    refine ⟨hq.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).2 ?_⟩
    exact (lintegral_qKernel hα hx).trans_lt ENNReal.one_lt_top
  obtain ⟨C, hC⟩ := exists_abs_mul_stableDensity_le hα
  have hbound {r : ℝ} : stableDensityAt α r u ≤ C / u := by
    apply (le_div_iff₀ hu).2
    simpa only [stableDensityAt, mul_right_comm, mul_comm u] using
      (le_abs_self _).trans (hC (r ^ (-1 / α) * u))
  have hqi' : IntegrableOn (fun t => qKernel α t u) (Ioo 0 1) :=
    hqi.mono_set Ioo_subset_Ioi_self
  refine (hqi'.mul_const (C / u)).mono' (hq.mul hp).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hα hu.le ht)]
  exact mul_le_mul_of_nonneg_left hbound (qKernel_nonneg hα ht.1 hu.le)

private theorem inf_le_iff_prefix_inf_le_ae {x : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    {f : D 1 ℝ | (⨅ t, f t) ≤ -x} =ᵐ[(stableBridgeLaw α : Measure (D 1 ℝ))]
      ⋃ n : ℕ, {f | (⨅ t, restrict (E := ℝ) (bridgeHorizon_lt_one n).le f t) ≤ -x} := by
  filter_upwards [stableBridgeLaw_ae_existsUnique_continuous_minimizer hα] with f hf
  obtain ⟨_, g, _, hg1, _, hg, _⟩ := hf
  apply propext
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_bridgeHorizon_ge hg1
    refine ⟨n, ?_⟩
    rwa [iInf_restrict_eq_of_genMin (bridgeHorizon_pos n).le (bridgeHorizon_lt_one n).le f hg hn]
  · rintro ⟨n, hn⟩
    let _ : Nonempty (Icc (0 : ℝ) (bridgeHorizon n)) :=
      ⟨⟨0, le_rfl, (bridgeHorizon_pos n).le⟩⟩
    refine le_trans (le_ciInf fun t => ?_) hn
    exact ciInf_le (isBounded_range f).bddBelow
      ⟨t, t.2.1, t.2.2.trans (bridgeHorizon_lt_one n).le⟩

/-- The nonnegative-integral form of the bridge supremum law (7) of Theorem 12
(`thm:Xbr`). -/
theorem measure_sup_ge_eq_lintegral (hα : 1 < α ∧ α ≤ 2) {u : ℝ} (hu : 0 < u) :
    (stableBridgeLaw α : Measure (D 1 ℝ)) {f | u ≤ ⨆ t, f t} =
      ∫⁻ t in Ioo 0 1, ENNReal.ofReal
        (qKernel α t u * stableDensityAt α (1 - t) u / stableDensity α 0) := by
  let x : ℝ≥0 := ⟨u, hu.le⟩
  let T (n : ℕ) : ℝ≥0 := ⟨bridgeHorizon n, (bridgeHorizon_pos n).le⟩
  let E (n : ℕ) : Set (D 1 ℝ) :=
    {f | (⨅ t, restrict (E := ℝ) (bridgeHorizon_lt_one n).le f t) ≤ -u}
  let J (n : ℕ) := Ioo (0 : ℝ) (bridgeHorizon n)
  let F (t : ℝ) := ENNReal.ofReal
    (qKernel α t u * stableDensityAt α (1 - t) u / stableDensity α 0)
  let ν := (volume : Measure ℝ).withDensity F
  have hE : Monotone E := by
    intro m n hmn f hf
    let _ : Nonempty (Icc (0 : ℝ) (bridgeHorizon m)) :=
      ⟨⟨0, le_rfl, (bridgeHorizon_pos m).le⟩⟩
    change (⨅ t, restrict (E := ℝ) (bridgeHorizon_lt_one m).le f t) ≤ -u at hf
    change (⨅ t, restrict (E := ℝ) (bridgeHorizon_lt_one n).le f t) ≤ -u
    refine le_trans (le_ciInf fun t => ?_) hf
    exact ciInf_le (isBounded_range (restrict (E := ℝ) (bridgeHorizon_lt_one n).le f)).bddBelow
      ⟨t, t.2.1, t.2.2.trans (strictMono_bridgeHorizon.monotone hmn)⟩
  have hJ : Monotone J := fun _ _ hmn =>
    Ioo_subset_Ioo_right (strictMono_bridgeHorizon.monotone hmn)
  have hUnion : (⋃ n, J n) = Ioo 0 1 := by
    ext t
    simp only [mem_iUnion, J, mem_Ioo]
    constructor
    · rintro ⟨n, ht0, htn⟩
      exact ⟨ht0, htn.trans (bridgeHorizon_lt_one n)⟩
    · rintro ⟨ht0, ht1⟩
      obtain ⟨s, hts, hs1⟩ := exists_between ht1
      obtain ⟨n, hn⟩ := exists_bridgeHorizon_ge hs1
      exact ⟨n, ht0, hts.trans_le hn⟩
  calc
    _ = (stableBridgeLaw α : Measure (D 1 ℝ)) (⋃ n, E n) :=
      (measure_sup_ge_eq_measure_inf_le hα u).trans (measure_congr (inf_le_iff_prefix_inf_le_ae hα))
    _ = ⨆ n, (stableBridgeLaw α : Measure (D 1 ℝ)) (E n) := hE.measure_iUnion
    _ = ⨆ n, ν (J n) := by
      congr 1
      funext n
      exact (measure_prefix_inf_le_eq_lintegral hα (T := T n) (x := x)
        (bridgeHorizon_pos n) (bridgeHorizon_lt_one n) hu).trans
          (withDensity_apply F measurableSet_Ioo).symm
    _ = ν (⋃ n, J n) := hJ.measure_iUnion.symm
    _ = _ := by rw [hUnion]; exact withDensity_apply F measurableSet_Ioo

private theorem kernel_reflect {u s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    qKernel α (1 - s) u * stableDensityAt α (1 - (1 - s)) u =
      u * bridgeSupIntegrand α u s := by
  have ht := sub_pos.mpr hs.2
  rw [sub_sub_cancel, qKernel_power ht, stableDensityAt, bridgeSupIntegrand]
  rw [show -1 - 1 / α = -(1 + 1 / α) by ring, show -1 / α = -(1 / α) by ring,
    Real.rpow_neg ht.le, Real.rpow_neg ht.le, Real.rpow_neg hs.1.le]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring_nf

private theorem density_zero_inv_eq_gamma (hα : 1 < α ∧ α ≤ 2) :
    (stableDensity α 0)⁻¹ = |Real.Gamma (-1 / α)| := by
  have ha := lt_trans zero_lt_one hα.1
  have hneg : -1 / α < 0 := div_neg_of_neg_of_pos (by norm_num) ha
  have hrec := Real.Gamma_add_one hneg.ne
  rw [show -1 / α + 1 = 1 - 1 / α by ring] at hrec
  have hG := Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one ha).mpr hα.1))
  have hG' : Real.Gamma (-1 / α) < 0 := by
    by_contra! h
    exact hG.not_ge (hrec.trans_le (mul_nonpos_of_nonpos_of_nonneg hneg.le h))
  rw [abs_of_neg hG', stableDensity_zero_eq_inv_theta_gamma hα, one_div, inv_inv, hrec]
  field_simp

end Theorem12

open Theorem12

/-- Theorem 12 (`thm:Xbr`): the law of the supremum of the bridge, with a convergent integral. -/
theorem theorem12_proof (hα : 1 < α ∧ α ≤ 2) {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable (bridgeSupIntegrand α u) volume 0 1 ∧
      bridgeSupTail α u =
        |Real.Gamma (-1 / α)| * u * ∫ s in (0 : ℝ)..1, bridgeSupIntegrand α u s := by
  let K (t : ℝ) := qKernel α t u * stableDensityAt α (1 - t) u
  have hK : IntegrableOn K (Ioo 0 1) := integrableOn_bridgeKernel hα hu
  have hKi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hK
  have hKr : IntervalIntegrable (fun s => K (1 - s)) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hKi.comp_sub_left 1).symm
  have hI : IntervalIntegrable (bridgeSupIntegrand α u) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hKr).const_mul u⁻¹
      |>.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    change u⁻¹ * K (1 - s) = bridgeSupIntegrand α u s
    have hreflect : K (1 - s) = u * bridgeSupIntegrand α u s := kernel_reflect hs
    rw [hreflect, ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul]
  refine ⟨hI, ?_⟩
  have hd := stableDensity_zero_pos hα
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun t => K t / stableDensity α 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact div_nonneg (kernel_nonneg hα hu.le ht) hd.le
  have hprob := measure_sup_ge_eq_lintegral hα hu
  change _ = ∫⁻ t in Ioo 0 1, ENNReal.ofReal (K t / stableDensity α 0) at hprob
  unfold bridgeSupTail Measure.real
  rw [hprob, ← ofReal_integral_eq_lintegral_ofReal (hK.div_const _) hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_div, div_eq_inv_mul,
    density_zero_inv_eq_gamma hα, mul_assoc]
  congr 1
  calc
    (∫ t in Ioo (0 : ℝ) 1, K t) = ∫ t in (0 : ℝ)..1, K t := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ = ∫ s in (0 : ℝ)..1, K (1 - s) := by
      rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    _ = ∫ s in (0 : ℝ)..1, u * bridgeSupIntegrand α u s :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun _ hs => kernel_reflect hs
    _ = _ := intervalIntegral.integral_const_mul _ _

end StableBGWTailBounds
