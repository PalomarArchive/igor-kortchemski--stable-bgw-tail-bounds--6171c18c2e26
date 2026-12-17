/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs

import StableBGWTailBounds.Proofs.Theorem3
import StableBGWTailBounds.Proofs.TreeTransfer
import StableBGWTailBounds.Proofs.ForestTransfer
import BGW.StableTrees.ExactPlaneTreeLaw
import BGW.LocallyFinite.NongenericAttachedForestAuxJump
import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxClock
import BGW.Probability.TimeChange.AbsorptionMeanConvergence
import BGW.Probability.WeakConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Proof of Proposition 18

The scaled Łukasiewicz paths converge to the excursion, the maximal jump is continuous, and the
tail bound of Theorem 3 gives uniformly bounded moments of every order.
-/

public section

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.Skorokhod
open scoped Topology ENNReal unitInterval

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

namespace Proposition18

open BGW.Laminations.SimplyGeneratedNoncrossingPartition

private lemma degrees_ne_nil (t : PlaneTree) : t.degrees ≠ [] := by
  intro h
  have hl := congrArg List.length h
  simp only [PlaneTree.length_degrees, List.length_nil] at hl
  have hs := t.size_pos
  omega

private lemma maxDegree_getElem_idxOf (t : PlaneTree) :
    t.degrees[t.degrees.idxOf t.maxDegree]'(List.idxOf_lt_length_of_mem
      (BGW.Probability.WordStatistics.listMaxDegree_mem (degrees_ne_nil t))) = t.maxDegree := by
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem
    (BGW.Probability.WordStatistics.listMaxDegree_mem (degrees_ne_nil t)))

private lemma increment_getElem_le_maxDegree_sub_one (t : PlaneTree) {i : ℕ}
    (hi : i < t.increments.length) :
    ((t.increments[i] : ℤ) : ℝ) ≤ (t.maxDegree : ℝ) - 1 := by
  have hideg : i < t.degrees.length := by simpa [PlaneTree.increments] using hi
  have hle : t.degrees[i] ≤ t.maxDegree :=
    BGW.Probability.WordStatistics.le_listMaxDegree_of_mem (List.getElem_mem hideg)
  simp only [PlaneTree.increments, List.getElem_map]
  exact_mod_cast (Int.sub_le_sub_right (show (t.degrees[i] : ℤ) ≤ t.maxDegree by exact_mod_cast hle) 1)

/-- The maximal jump of the scaled Lukasiewicz path is the scaled maximum increment,
provided the tree has an edge. -/
lemma maxJump_stepPath_increments (t : PlaneTree) {b : ℝ} (hb : 0 < b)
    (ht : 1 ≤ t.maxDegree) :
    maxJump (stepPath t.increments b) = ((t.maxDegree : ℝ) - 1) / b := by
  have hlen : 0 < t.increments.length := by simp [t.size_pos]
  have hu : 0 ≤ ((t.maxDegree : ℝ) - 1) / b :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast ht)) hb.le
  apply le_antisymm
  · rw [LocallyFinite.NongenericAttachedForest.maxJump_le_iff zero_le_one hu]
    intro s
    change pathJump (stepPath t.increments b) s ≤ ((t.maxDegree : ℝ) - 1) / b
    by_cases hs : 0 < pathJump (stepPath t.increments b) s
    · obtain ⟨l, hl, rfl, hleft, -⟩ := stepPath_jump_grid t.increments b hb hlen hs
      rw [pathJump, stepPath_gridTime t.increments b hlen (Nat.succ_le_of_lt hl), hleft,
        List.sum_take_succ t.increments l hl]
      push_cast
      rw [← sub_div]
      simpa only [add_sub_cancel_left] using
        div_le_div_of_nonneg_right (increment_getElem_le_maxDegree_sub_one t hl) hb.le
    · exact (le_of_not_gt hs).trans hu
  · let i := t.degrees.idxOf t.maxDegree
    have hideg : i < t.degrees.length := by
      exact List.idxOf_lt_length_of_mem
        (BGW.Probability.WordStatistics.listMaxDegree_mem (degrees_ne_nil t))
    have hi : i < t.increments.length := by simpa [PlaneTree.increments] using hideg
    let s : I := gridTime t.increments (i + 1) (Nat.succ_le_of_lt hi)
    have hs : 0 < s := by
      change 0 < ((i + 1 : ℕ) : ℝ) / (t.increments.length : ℝ)
      positivity
    have hgrid : (t.increments.length : ℝ) * (s : ℝ) = (i + 1 : ℕ) := by
      change (t.increments.length : ℝ) * (((i + 1 : ℕ) : ℝ) / t.increments.length) =
        (i + 1 : ℕ)
      field_simp [Nat.cast_ne_zero.mpr hlen.ne']
    have hceil : (⌈((i + 1 : ℕ) : ℝ)⌉ - 1).toNat = i := by simp
    have hleft := leftLim_stepPath t.increments b hlen hs
    rw [hgrid, hceil] at hleft
    have hvalue := stepPath_gridTime t.increments b hlen (Nat.succ_le_of_lt hi)
    change stepPath t.increments b s = ((t.increments.take (i + 1)).sum : ℝ) / b at hvalue
    have hjump : pathJump (stepPath t.increments b) s = ((t.maxDegree : ℝ) - 1) / b := by
      rw [pathJump, hvalue, hleft, List.sum_take_succ t.increments i hi]
      have hget : t.increments[i] = (t.maxDegree : ℤ) - 1 := by
        simp only [PlaneTree.increments, List.getElem_map]
        rw [show t.degrees[i]'(by simpa [PlaneTree.increments] using hi) = t.maxDegree from
          maxDegree_getElem_idxOf t]
      rw [hget]
      push_cast
      ring
    calc
      ((t.maxDegree : ℝ) - 1) / b = pathJump (stepPath t.increments b) s := hjump.symm
      _ ≤ max (pathJump (stepPath t.increments b) s) 0 := le_max_left _ _
      _ ≤ maxJump (stepPath t.increments b) := le_ciSup (bddAbove_maxJump _) s

private lemma one_le_maxDegree_of_two_le_size {t : PlaneTree} (ht : 2 ≤ t.size) :
    1 ≤ t.maxDegree := by
  by_contra hΔ
  have hzero : t.maxDegree = 0 := Nat.eq_zero_of_not_pos hΔ
  have hsum : t.degrees.sum = 0 := by
    apply List.sum_eq_zero
    intro d hd
    exact Nat.eq_zero_of_le_zero
      ((BGW.Probability.WordStatistics.le_listMaxDegree_of_mem hd).trans_eq hzero)
  have hsize := t.sum_degrees_add_one
  omega

private lemma eventually_admissible (h : StableDomain μ α B) (hap : Aperiodic μ) :
    ∀ᶠ n : ℕ in atTop, Admissible μ n := by
  obtain ⟨N, hN⟩ := Attraction.sizeProb_pos_iff h
  have hspan : Scalar.latticeSpan μ = 1 :=
    latticeSpan_eq_one_of_aperiodic h.critical h.nondegenerate hap
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (admissible_iff μ n).mpr
  apply (hN n hn).mpr
  rw [hspan]
  exact one_dvd _

private lemma exists_exponential_moment_bound {r C D : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hD : 0 < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
      [IsProbabilityMeasure ν] (f : Ω → ℝ), Measurable f → (∀ x, 0 ≤ f x) →
      (∀ s : ℝ, 0 < s → ν {x | s ≤ f x} ≤ ENNReal.ofReal (C * Real.exp (-D * s))) →
      Integrable (fun x => f x ^ r) ν ∧ (∫⁻ x, ‖f x‖ₑ ^ r ∂ν) ≤ ENNReal.ofReal K := by
  let g : ℝ → ℝ := fun t => C * Real.exp (-D * t) * t ^ (r - 1)
  have hgI : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := r - 1) (p := 1) (b := D)
      (by linarith) zero_lt_one hD
    have hiC := hi.const_mul C
    simpa only [IntegrableOn, g, Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using hiC
  have hg0 : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) (Real.rpow_nonneg ht.le _)
  let Z : ℝ≥0∞ := ENNReal.ofReal r * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t)
  have hZ : Z ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((hasFiniteIntegral_iff_ofReal hg0).mp hgI.hasFiniteIntegral).ne
  refine ⟨Z.toReal + 1, by positivity, ?_⟩
  intro Ω _ ν _ f hf hf0 htail
  have hm_ofReal : (∫⁻ x, ENNReal.ofReal (f x ^ r) ∂ν) ≤ Z := by
    rw [lintegral_rpow_eq_lintegral_meas_le_mul ν (Eventually.of_forall hf0) hf.aemeasurable hr]
    apply mul_le_mul_right
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    calc
      ν {x | t ≤ f x} * ENNReal.ofReal (t ^ (r - 1)) ≤
          ENNReal.ofReal (C * Real.exp (-D * t)) * ENNReal.ofReal (t ^ (r - 1)) :=
        mul_le_mul_left (htail t ht) _
      _ = ENNReal.ofReal (g t) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_nonneg _))]
  have hm : (∫⁻ x, ‖f x‖ₑ ^ r ∂ν) ≤ Z := by
    calc
      (∫⁻ x, ‖f x‖ₑ ^ r ∂ν) = ∫⁻ x, ENNReal.ofReal (f x ^ r) ∂ν := by
        apply lintegral_congr
        intro x
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hf0 x),
          ENNReal.ofReal_rpow_of_nonneg (hf0 x) hr.le]
      _ ≤ Z := hm_ofReal
  have hfi : HasFiniteIntegral (fun x => f x ^ r) ν := by
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      Real.rpow_nonneg (hf0 x) r)).mpr
    exact hm_ofReal.trans_lt (lt_top_iff_ne_top.mpr hZ)
  refine ⟨⟨(hf.pow measurable_const).aestronglyMeasurable, hfi⟩, ?_⟩
  calc
    (∫⁻ x, ‖f x‖ₑ ^ r ∂ν) ≤ Z := hm
    _ = ENNReal.ofReal Z.toReal := (ENNReal.ofReal_toReal hZ).symm
    _ ≤ ENNReal.ofReal (Z.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

private lemma exactPlaneTreeLaw_toMeasure (n : ℕ) (hn : Admissible μ n) :
    (Looptrees.exactPlaneTreeLaw μ n : Measure PlaneTree) = condTreeLaw μ n := by
  apply Measure.ext
  intro A hA
  rw [Looptrees.exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply Looptrees.measurable_finiteTreeOrLeaf hA,
    DiscreteForest.exactTreeLaw_toMeasure μ n ((admissible_iff μ n).mp hn),
    condTreeLaw_apply]
  apply measure_congr
  filter_upwards [ae_cond_mem (LocallyFinite.measurableSet_sizeEvent n)] with T hT
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hT.1
  simp only [Set.mem_preimage, Set.mem_image, Looptrees.finiteTreeOrLeaf_toLocallyFinite]
  apply propext
  constructor
  · intro ht
    exact ⟨t, ht, rfl⟩
  · rintro ⟨s, hs, hst⟩
    have : s = t := PlaneTree.toLocallyFinite_injective hst
    simpa [this] using hs

end Proposition18

/-- Proposition 18: for `1 < α < 2` and `p ≥ 1`, the `p`-th moment of `Δ(t_n) / B_n` converges to
the `p`-th moment of the maximal jump of the excursion, which is finite. -/
theorem proposition18_proof (h : StableDomain μ α B) (hα2 : α < 2) (hap : Aperiodic μ) {p : ℝ}
    (hp : 1 ≤ p) :
    Integrable (fun f => maxJump f ^ p) (levyExcLaw α : Measure (D 1 ℝ)) ∧
      Tendsto (fun n => ∫ t, (t.maxDegree : ℝ) ^ p / B n ^ p ∂condTreeLaw μ n) atTop
        (𝓝 (∫ f, maxJump f ^ p ∂(levyExcLaw α : Measure (D 1 ℝ)))) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Proposition18.eventually_admissible h hap)
  let N := max N₀ 2
  let q : ℕ → ℕ := fun k => k + N
  have hqtop : Tendsto q atTop atTop := tendsto_add_atTop_nat N
  have hq (k : ℕ) : Admissible μ (q k) :=
    hN₀ (q k) ((le_max_left N₀ 2).trans (Nat.le_add_left N k))
  have hq2 (k : ℕ) : 2 ≤ q k :=
    (le_max_right N₀ 2).trans (Nat.le_add_left N k)
  have hqB (k : ℕ) : 0 < B (q k) :=
    h.pos (q k) (le_trans (by norm_num) (hq2 k))
  let pathLaw : ℕ → ProbabilityMeasure (D 1 ℝ) := fun k =>
    (Looptrees.exactPlaneTreeLaw μ (q k)).map
      (fun t => stepPath t.increments (B (q k)))
  let limitJump : ProbabilityMeasure ℝ := (levyExcLaw α).map maxJump
  let degreeLaw : ℕ → ProbabilityMeasure ℝ := fun k =>
    (Looptrees.exactPlaneTreeLaw μ (q k)).map
      (fun t => (t.maxDegree : ℝ) / B (q k))
  have hpath : Tendsto pathLaw atTop (𝓝 (levyExcLaw α)) :=
    Looptrees.tendsto_exactPlaneTree_stepPath h hqtop
      (fun k => (admissible_iff μ (q k)).mp (hq k))
  have hjumps : Tendsto (fun k => (pathLaw k).map maxJump) atTop (𝓝 limitJump) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous pathLaw (levyExcLaw α) hpath
      lipschitzWith_two_maxJump.continuous
  have hsmall : Tendsto (fun k => 1 / B (q k)) atTop (𝓝 0) := by
    have htop : Tendsto B atTop atTop := h.isRealStableAttracted.tendsto_norming_atTop
    have hzero := tendsto_inv_atTop_zero.comp (htop.comp hqtop)
    simpa only [Function.comp_def, one_div] using hzero
  have herr (ε : ℝ) (hε : 0 < ε) : Tendsto (fun k =>
      (pathLaw k : Measure (D 1 ℝ)).real {f | ε < dist (1 / B (q k)) 0}) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hsmall) ε hε
    filter_upwards [eventually_ge_atTop M] with k hk
    have hk' := hM k hk
    have hs : {f : D 1 ℝ | ε < dist (1 / B (q k)) 0} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact not_lt_of_ge hk'.le
    rw [hs, measureReal_empty]
  have hjoint := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error pathLaw
    (fun _ => lipschitzWith_two_maxJump.continuous.measurable) (fun _ => measurable_const)
    hjumps herr
  have hadd := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun k => (pathLaw k).map (fun f => (maxJump f, 1 / B (q k))))
    (limitJump.map (fun x => (x, 0))) hjoint (continuous_add : Continuous fun z : ℝ × ℝ => z.1 + z.2)
  have hlim : (limitJump.map (fun x => (x, 0))).map (fun z : ℝ × ℝ => z.1 + z.2) =
      limitJump := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun z : ℝ × ℝ => z.1 + z.2)
      (Measure.map (fun x : ℝ => (x, 0)) (limitJump : Measure ℝ)) = (limitJump : Measure ℝ)
    have hm : Measurable (fun x : ℝ => (x, (0 : ℝ))) := measurable_id.prodMk measurable_const
    rw [Measure.map_map continuous_add.measurable hm]
    simp [Function.comp_def]
  rw [hlim] at hadd
  have hshift : Tendsto (fun k => (pathLaw k).map
      (fun f => maxJump f + 1 / B (q k))) atTop (𝓝 limitJump) := by
    apply hadd.congr'
    filter_upwards with k
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun z : ℝ × ℝ => z.1 + z.2)
      (Measure.map (fun f => (maxJump f, 1 / B (q k))) (pathLaw k : Measure (D 1 ℝ))) =
        Measure.map (fun f => maxJump f + 1 / B (q k)) (pathLaw k : Measure (D 1 ℝ))
    rw [Measure.map_map continuous_add.measurable
      (lipschitzWith_two_maxJump.continuous.measurable.prodMk measurable_const)]
    simp [Function.comp_def]
  have hpoint (k : ℕ) : ∀ᵐ t ∂(Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree),
      maxJump (stepPath t.increments (B (q k))) + 1 / B (q k) =
        (t.maxDegree : ℝ) / B (q k) := by
    rw [Proposition18.exactPlaneTreeLaw_toMeasure (q k) (hq k)]
    filter_upwards [ae_cond_mem (MeasurableSet.of_discrete : MeasurableSet {t : PlaneTree |
      t.size = q k})] with t ht
    have htD : 1 ≤ t.maxDegree :=
      Proposition18.one_le_maxDegree_of_two_le_size (ht ▸ hq2 k)
    rw [Proposition18.maxJump_stepPath_increments t (hqB k) htD, ← add_div]
    congr 1
    ring
  have hdegree : Tendsto degreeLaw atTop (𝓝 limitJump) := by
    apply hshift.congr'
    filter_upwards with k
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun f => maxJump f + 1 / B (q k))
      (Measure.map (fun t => stepPath t.increments (B (q k)))
        (Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree)) =
      Measure.map (fun t => (t.maxDegree : ℝ) / B (q k))
        (Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree)
    have hm : Measurable (fun f : D 1 ℝ => maxJump f + 1 / B (q k)) :=
      lipschitzWith_two_maxJump.continuous.measurable.add measurable_const
    rw [Measure.map_map hm measurable_from_top]
    exact Measure.map_congr (hpoint k)
  have hδα : (1 : ℝ) < α / (α - 1) := by
    have h₂ : (2 : ℝ) < α / (α - 1) := by
      apply (lt_div_iff₀ (sub_pos.mpr h.alpha_mem.1)).mpr
      linarith
    exact one_lt_two.trans h₂
  obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ := theorem3_proof h zero_lt_one hδα
  have hdegreeTail (k : ℕ) (u : ℝ) (hu : 0 < u) :
      (Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree)
          {t | u ≤ (t.maxDegree : ℝ) / B (q k)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * u)) := by
    have hset : {t : PlaneTree | u ≤ (t.maxDegree : ℝ) / B (q k)} =
        {t | u * B (q k) ≤ (t.maxDegree : ℝ)} := by
      ext t
      exact le_div_iff₀ (hqB k)
    rw [hset, Proposition18.exactPlaneTreeLaw_toMeasure (q k) (hq k)]
    let _ : IsProbabilityMeasure (condTreeLaw μ (q k)) := by
      rw [← Proposition18.exactPlaneTreeLaw_toMeasure (q k) (hq k)]
      infer_instance
    calc
      (condTreeLaw μ (q k)) {t | u * B (q k) ≤ (t.maxDegree : ℝ)} =
          ENNReal.ofReal ((condTreeLaw μ (q k)).real
            {t | u * B (q k) ≤ (t.maxDegree : ℝ)}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (C₁ * Real.exp (-C₂ * u)) :=
        ENNReal.ofReal_le_ofReal (by simpa using htail u hu.le (q k) (hq k))
  obtain ⟨K, hK, hmom⟩ := Proposition18.exists_exponential_moment_bound
    (r := p + 1) (C := C₁) (D := C₂) (by linarith) hC₁.le hC₂
  have hmoment (k : ℕ) : (∫⁻ x, ‖x‖ₑ ^ (p + 1) ∂(degreeLaw k : Measure ℝ)) ≤
      ENNReal.ofReal K := by
    change (∫⁻ x, ‖x‖ₑ ^ (p + 1) ∂Measure.map (fun t => (t.maxDegree : ℝ) / B (q k))
      (Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree)) ≤ _
    have hmeas : Measurable (fun x : ℝ => ‖x‖ₑ ^ (p + 1)) := measurable_id.enorm.pow_const _
    rw [lintegral_map hmeas measurable_from_top]
    exact (hmom (Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree)
      (fun t => (t.maxDegree : ℝ) / B (q k)) measurable_from_top
      (fun t => div_nonneg (Nat.cast_nonneg _) (hqB k).le) (hdegreeTail k)).2
  have hp0 : 0 < p := by linarith
  have hm := BGW.Probability.TimeChange.tendsto_integral_rpow_of_lintegral_rpow_le
    degreeLaw limitJump hdegree (q := p) (β := p + 1) (C := K) hp0 (by linarith) hmoment
  have hJ0 (f : D 1 ℝ) : 0 ≤ maxJump f := Real.iSup_nonneg fun _ => le_max_right _ _
  have hIntLimit : Integrable (fun f => maxJump f ^ p) (levyExcLaw α : Measure (D 1 ℝ)) := by
    have hi := hm.2.1.comp_measurable lipschitzWith_two_maxJump.continuous.measurable
    simpa only [Function.comp_def, abs_of_nonneg (hJ0 _)] using hi
  have hlimIntegral : (∫ x, |x| ^ p ∂(limitJump : Measure ℝ)) =
      ∫ f, maxJump f ^ p ∂(levyExcLaw α : Measure (D 1 ℝ)) := by
    change (∫ x, |x| ^ p ∂Measure.map maxJump (levyExcLaw α : Measure (D 1 ℝ))) = _
    have hc : Continuous (fun x : ℝ => |x| ^ p) :=
      (Real.continuous_rpow_const hp0.le).comp continuous_abs
    rw [integral_map lipschitzWith_two_maxJump.continuous.measurable.aemeasurable
      hc.aestronglyMeasurable]
    simp only [abs_of_nonneg (hJ0 _)]
  have hseq (k : ℕ) : (∫ x, |x| ^ p ∂(degreeLaw k : Measure ℝ)) =
      ∫ t, (t.maxDegree : ℝ) ^ p / B (q k) ^ p ∂condTreeLaw μ (q k) := by
    change (∫ x, |x| ^ p ∂Measure.map (fun t => (t.maxDegree : ℝ) / B (q k))
      (Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree)) = _
    have hc : Continuous (fun x : ℝ => |x| ^ p) :=
      (Real.continuous_rpow_const hp0.le).comp continuous_abs
    rw [integral_map measurable_from_top.aemeasurable hc.aestronglyMeasurable]
    simp only [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (hqB k).le),
      Real.div_rpow (Nat.cast_nonneg _) (hqB k).le]
    rw [Proposition18.exactPlaneTreeLaw_toMeasure (q k) (hq k)]
  have hshiftMoments : Tendsto (fun k =>
      ∫ t, (t.maxDegree : ℝ) ^ p / B (q k) ^ p ∂condTreeLaw μ (q k)) atTop
      (𝓝 (∫ f, maxJump f ^ p ∂(levyExcLaw α : Measure (D 1 ℝ)))) := by
    have ht := hm.2.2
    simp only [hseq, hlimIntegral] at ht
    exact ht
  refine ⟨hIntLimit, ?_⟩
  apply (tendsto_add_atTop_iff_nat (f := fun n =>
    ∫ t, (t.maxDegree : ℝ) ^ p / B n ^ p ∂condTreeLaw μ n) N).mp
  simpa only [q] using hshiftMoments

end StableBGWTailBounds
