/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
public import BGW.Spine.SurvivedGenerationTail
public import BGW.Probability.LaplaceContinuity
import StableBGWTailBounds.Proofs.SurvivingTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Limit laws for Remark 25

Laplace continuity for normalized survived generations and elementary properties of their limit
transform.
-/

public section

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.StableTrees.Survival
open BGW.LocallyFinite
open scoped ENNReal Topology

namespace StableBGWTailBounds.Remark25

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

/-- The Laplace transform appearing in Remark 25 (`eq:cvZ0`). -/
@[expose] noncomputable def limitTransform (r lam : ℝ) : ℝ :=
  1 - lam / (1 + lam ^ r) ^ (1 / r)

/-- The exponential of this logarithmic exponent is `limitTransform` on the nonnegative axis. -/
private noncomputable def limitExponent (r lam : ℝ) : ℝ := Real.log (limitTransform r lam)

/-- The transform is strictly positive at every nonnegative Laplace parameter. -/
theorem limitTransform_pos {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    0 < limitTransform r lam := by
  rcases hlam.eq_or_lt with rfl | hlam
  · simp [limitTransform, hr.ne']
  · have hbase : 0 ≤ lam ^ r := Real.rpow_nonneg hlam.le r
    have hden : lam < (1 + lam ^ r) ^ (1 / r) := by
      calc
        lam = (lam ^ r) ^ (1 / r) := by
          simpa [one_div] using (Real.rpow_rpow_inv hlam.le hr.ne').symm
        _ < (1 + lam ^ r) ^ (1 / r) := by
          apply Real.rpow_lt_rpow hbase
          · have := Real.rpow_pos_of_pos hlam r
            linarith
          · positivity
    have hden0 : 0 < (1 + lam ^ r) ^ (1 / r) := by positivity
    have hratio : lam / (1 + lam ^ r) ^ (1 / r) < 1 := (div_lt_one hden0).mpr hden
    unfold limitTransform
    linarith

private theorem limitTransform_zero {r : ℝ} (hr : 0 < r) : limitTransform r 0 = 1 := by
  simp [limitTransform, hr.ne']

private theorem continuousWithinAt_limitTransform {r : ℝ} (hr : 0 < r) :
    ContinuousWithinAt (limitTransform r) (Set.Ioi 0) 0 := by
  have hp : ContinuousWithinAt (fun lam : ℝ => lam ^ r) (Set.Ioi 0) 0 :=
    continuousWithinAt_id.rpow_const (Or.inr hr.le)
  have hd : ContinuousWithinAt (fun lam : ℝ => (1 + lam ^ r) ^ (1 / r))
      (Set.Ioi 0) 0 := by
    exact (continuousWithinAt_const.add hp).rpow_const (Or.inr (by positivity))
  have hd0 : (1 + (0 : ℝ) ^ r) ^ (1 / r) ≠ 0 := by simp [hr.ne']
  exact continuousWithinAt_const.sub (continuousWithinAt_id.div hd hd0)

private theorem continuousWithinAt_exp_limitExponent {r : ℝ} (hr : 0 < r) :
    ContinuousWithinAt (fun lam => Real.exp (limitExponent r lam)) (Set.Ioi 0) 0 := by
  have hlog := (continuousWithinAt_limitTransform hr).log (by simp [limitTransform_zero hr])
  exact Real.continuous_exp.continuousAt.comp_continuousWithinAt hlog

/-- The law on `ℝ` of the normalized `n`-th generation conditioned on survival. -/
noncomputable def normalizedGenerationLaw (h : StableDomain μ α B) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  let Q : ProbabilityMeasure LocallyFinite.Tree :=
    ⟨(bienaymeLaw μ.toMeasure)[|survivalEvent n], by
      apply cond_isProbabilityMeasure
      have hp := survivalProb_pos h.critical h.nondegenerate n
      rw [survivalProb, ← survivalEvent_eq_compl_extinctBy, measureReal_def] at hp
      exact (ENNReal.toReal_pos_iff.mp hp).1.ne'⟩
  Q.map (Spine.survivedGeneration μ n)

private theorem measurable_survivedGeneration (μ : PMF ℕ) (n : ℕ) :
    Measurable (Spine.survivedGeneration μ n) := by
  exact measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (measurable_generationSize n))

private theorem normalizedGenerationLaw_toMeasure (h : StableDomain μ α B) (n : ℕ) :
    (normalizedGenerationLaw h n : Measure ℝ) =
      ((bienaymeLaw μ.toMeasure)[|survivalEvent n]).map (Spine.survivedGeneration μ n) := rfl

private theorem normalizedGenerationLaw_integral (h : StableDomain μ α B) (n : ℕ)
    {lam : ℝ} :
    (∫ z, Real.exp (-lam * z) ∂(normalizedGenerationLaw h n : Measure ℝ)) =
      ∫ T, Real.exp (-lam * Spine.survivedGeneration μ n T)
        ∂((bienaymeLaw μ.toMeasure)[|survivalEvent n]) := by
  rw [normalizedGenerationLaw_toMeasure, integral_map
    (measurable_survivedGeneration μ n).aemeasurable (by fun_prop)]

/-- Real masses under the normalized generation law are conditional masses of the preimage. -/
theorem normalizedGenerationLaw_real (h : StableDomain μ α B) (n : ℕ)
    (A : Set ℝ) (hA : MeasurableSet A) :
    (normalizedGenerationLaw h n : Measure ℝ).real A =
      ((bienaymeLaw μ.toMeasure)[|survivalEvent n]).real
        (Spine.survivedGeneration μ n ⁻¹' A) := by
  rw [measureReal_def, normalizedGenerationLaw_toMeasure, Measure.map_apply
    (measurable_survivedGeneration μ n) hA, measureReal_def]

/-- The limit law has no mass on the negative half-line. -/
private theorem normalizedGenerationLaw_Iio_zero (h : StableDomain μ α B) (n : ℕ) :
    (normalizedGenerationLaw h n : Measure ℝ) (Set.Iio 0) = 0 := by
  rw [normalizedGenerationLaw_toMeasure, Measure.map_apply
    (measurable_survivedGeneration μ n) measurableSet_Iio]
  have hempty : Spine.survivedGeneration μ n ⁻¹' Set.Iio 0 = ∅ := by
    ext T
    simp only [Spine.survivedGeneration, Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false,
      iff_false, not_lt]
    exact mul_nonneg (survivalProb_mem_Icc μ n).1 (Nat.cast_nonneg _)
  rw [hempty, measure_empty]

/-- For large `λ`, the transform is at least a fixed multiple of `λ^(-r)`. -/
theorem eventually_limitTransform_lower {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∀ᶠ lam : ℝ in atTop, ((1 / r) / 2) * lam ^ (-r) ≤ limitTransform r lam := by
  have hy : Tendsto (fun lam : ℝ => lam ^ (-r)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hr
  have hqy : ∀ᶠ lam : ℝ in atTop, (1 / r) * lam ^ (-r) ≤ 1 := by
    have ht := hy.const_mul (1 / r)
    rw [mul_zero] at ht
    exact (ht.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h => h.le
  filter_upwards [hqy, eventually_gt_atTop 0] with lam hqy hlam
  let y := lam ^ (-r)
  let q := 1 / r
  let u := (1 + y) ^ q
  have hy0 : 0 < y := Real.rpow_pos_of_pos hlam _
  have hq : 1 ≤ q := by
    dsimp [q]
    exact one_le_one_div hr hr1
  have hy1 : -1 ≤ y := by linarith
  have hubern : 1 + q * y ≤ u := one_add_mul_self_le_rpow_one_add hy1 hq
  have hy' : y = (lam ^ r)⁻¹ := Real.rpow_neg hlam.le r
  have hlr : lam ^ r ≠ 0 := (Real.rpow_pos_of_pos hlam r).ne'
  have hfactor : 1 + lam ^ r = lam ^ r * (1 + y) := by
    rw [hy']
    field_simp
    ring
  have hden : (1 + lam ^ r) ^ (1 / r) = lam * u := by
    rw [hfactor, Real.mul_rpow (Real.rpow_nonneg hlam.le r) (by positivity)]
    congr 1
    simpa [one_div] using Real.rpow_rpow_inv hlam.le hr.ne'
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hdiv : lam / (1 + lam ^ r) ^ (1 / r) = u⁻¹ := by
    rw [hden]
    field_simp
  have hinv : u⁻¹ ≤ (1 + q * y)⁻¹ :=
    inv_anti₀ (by positivity) hubern
  have hmain : q * y / (1 + q * y) ≤ 1 - u⁻¹ := by
    have hid : 1 - (1 + q * y)⁻¹ = q * y / (1 + q * y) := by
      field_simp
      ring
    rw [← hid]
    linarith
  have hhalf : q * y / 2 ≤ q * y / (1 + q * y) := by
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    have hqy0 : 0 ≤ q * y := by positivity
    nlinarith
  dsimp [q, y] at hhalf hmain ⊢
  have heq : 1 - u⁻¹ = limitTransform r lam := by
    unfold limitTransform
    rw [hdiv]
  convert hhalf.trans (hmain.trans_eq heq) using 1
  ring

/-- Exponential decay dominates every fixed negative power with any positive constant factor. -/
theorem eventually_exp_neg_le_mul_rpow {K : ℝ} (hK : 0 < K) (s : ℝ) :
    ∀ᶠ lam : ℝ in atTop, Real.exp (-lam) ≤ K * lam ^ (-s) := by
  have ht := tendsto_exp_div_rpow_atTop s
  have he : ∀ᶠ lam : ℝ in atTop, K⁻¹ ≤ Real.exp lam / lam ^ s :=
    ht.eventually_ge_atTop K⁻¹
  filter_upwards [he, eventually_gt_atTop 0] with lam he hlam
  have hs : 0 < lam ^ s := Real.rpow_pos_of_pos hlam _
  have hle : K⁻¹ * lam ^ s ≤ Real.exp lam := by
    apply (le_div_iff₀ hs).mp
    simpa [mul_comm] using he
  rw [Real.rpow_neg hlam.le, Real.exp_neg]
  have hpos : 0 < K⁻¹ * lam ^ s := mul_pos (inv_pos.mpr hK) hs
  calc
    (Real.exp lam)⁻¹ ≤ (K⁻¹ * lam ^ s)⁻¹ := inv_anti₀ hpos hle
    _ = K * (lam ^ s)⁻¹ := by field_simp

/-- For a nonnegative probability law, the Laplace transform bounds a lower-tail mass plus the
exponential at the truncation point. -/
theorem limitTransform_le_measureReal_Iic {r : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hneg : ν (Set.Iio 0) = 0)
    (hL : ∀ lam : ℝ, 0 ≤ lam →
      (∫ z, Real.exp (-lam * z) ∂ν) = limitTransform r lam)
    {lam x : ℝ} (hlam : 0 < lam) (_hx : 0 ≤ x) :
    limitTransform r lam ≤ ν.real (Set.Iic x) + Real.exp (-lam * x) := by
  have hint : Integrable (fun z : ℝ => Real.exp (-lam * z)) ν := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    have hnonneg : ∀ᵐ z : ℝ ∂ν, 0 ≤ z := by
      rw [ae_iff]
      have heq : {z : ℝ | ¬0 ≤ z} = Set.Iio 0 := by ext z; simp
      rw [heq]
      exact hneg
    filter_upwards [hnonneg] with z hz
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hz)
  let F : ℝ → ℝ := fun z => Set.indicator (Set.Iic x) (fun _ => 1) z + Real.exp (-lam * x)
  have hFi : Integrable F ν :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).add (integrable_const _)
  have hnonneg : ∀ᵐ z : ℝ ∂ν, 0 ≤ z := by
    rw [ae_iff]
    have heq : {z : ℝ | ¬0 ≤ z} = Set.Iio 0 := by ext z; simp
    rw [heq]
    exact hneg
  have hpoint : (fun z : ℝ => Real.exp (-lam * z)) ≤ᵐ[ν] F := by
    filter_upwards [hnonneg] with z hz
    by_cases hzx : z ≤ x
    · have he : Real.exp (-lam * z) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hz)
      dsimp [F]
      rw [Set.indicator_of_mem (s := Set.Iic x) hzx (fun _ => 1)]
      simp only [neg_mul] at he ⊢
      have hexp : 0 < Real.exp (-(lam * x)) := Real.exp_pos _
      linarith
    · have hxz : x < z := lt_of_not_ge hzx
      have he : Real.exp (-lam * z) ≤ Real.exp (-lam * x) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      dsimp [F]
      rw [Set.indicator_of_notMem (s := Set.Iic x) hzx (fun _ => 1), zero_add]
      simpa only [neg_mul] using he
  calc
    limitTransform r lam = ∫ z, Real.exp (-lam * z) ∂ν := (hL lam hlam.le).symm
    _ ≤ ∫ z, F z ∂ν := integral_mono_ae hint hFi hpoint
    _ = ν.real (Set.Iic x) + Real.exp (-lam * x) := by
      change (∫ z, Set.indicator (Set.Iic x) (fun _ => 1) z + Real.exp (-lam * x) ∂ν) = _
      rw [integral_add ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
        (integrable_const _), integral_indicator_const _ measurableSet_Iic, integral_const]
      simp

/-- Laplace continuity gives the weak limit of normalized survived generations and identifies its
transform at every nonnegative parameter. -/
theorem exists_normalizedGenerationLaw_limit (h : StableDomain μ α B) :
    ∃ Q : ProbabilityMeasure ℝ, Tendsto (normalizedGenerationLaw h) atTop (𝓝 Q) ∧
      (Q : Measure ℝ) (Set.Iio 0) = 0 ∧
      ∀ lam : ℝ, 0 ≤ lam →
        (∫ z, Real.exp (-lam * z) ∂(Q : Measure ℝ)) = limitTransform (α - 1) lam := by
  have hr : 0 < α - 1 := sub_pos.mpr h.alpha_mem.1
  have hL : ∀ s : ℝ, 0 < s → Tendsto
      (fun n => ∫ z, Real.exp (-s * z) ∂(normalizedGenerationLaw h n : Measure ℝ)) atTop
      (𝓝 (Real.exp (limitExponent (α - 1) s))) := by
    intro s hs
    rw [show Real.exp (limitExponent (α - 1) s) = limitTransform (α - 1) s from
      Real.exp_log (limitTransform_pos hr hs.le)]
    apply (Spine.tendsto_condGeneration_laplace h hs.le).congr
    intro n
    exact (normalizedGenerationLaw_integral h n).symm
  obtain ⟨Q, hweak, hQ⟩ := BGW.Probability.exists_tendsto_of_exponential_laplace_limit
    (limitExponent (α - 1)) (by simp [limitExponent, limitTransform_zero hr])
    (continuousWithinAt_exp_limitExponent hr) (normalizedGenerationLaw h) hL
  have hneg : (Q : Measure ℝ) (Set.Iio 0) = 0 := by
    have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak (G := Set.Iio (0 : ℝ)) isOpen_Iio
    have hz : ∀ n, (normalizedGenerationLaw h n : Measure ℝ) (Set.Iio 0) = 0 :=
      normalizedGenerationLaw_Iio_zero h
    simp [hz] at hopen
    exact hopen
  refine ⟨Q, hweak, hneg, fun lam hlam => ?_⟩
  rcases hlam.eq_or_lt with rfl | hlam
  · simp [limitTransform_zero hr]
  · rw [← Real.exp_log (limitTransform_pos hr hlam.le)]
    exact (hQ lam hlam).2

end StableBGWTailBounds.Remark25
