/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs

import StableBGWTailBounds.Proofs.WalkTransfer
import StableBGWTailBounds.Proofs.Remark14
import StableBGWTailBounds.Proofs.Corollary13
import StableBGWTailBounds.Proofs.StableDensityPos
import BGW.StableTrees.VervaatIto
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Optimality of the exponent in Theorem 9

The weak limit of the conditioned walks transfers the assumed upper bound to the supremum of the
stable excursion. Remark 14 then transfers it to the bridge, where Corollary 13 and the Gaussian
formula rule out every strictly larger exponent.
-/

public section

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.Skorokhod BGW.LocallyFinite
open Asymptotics
open scoped Topology ENNReal unitInterval

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

namespace Remark14Optimal

/-- A strict scaled step-path record gives a record at one of the indices in the statement of
Theorem 9, under the conditioned hitting-time law. -/
private lemma exactWalkLaw_sup_lt_real_le (h : StableDomain μ α B) {n : ℕ}
    (hn : BGW.StableTrees.Admissible μ n) {u : ℝ} (hu : 0 < u) :
    ((BGW.StableTrees.DiscreteBridge.exactWalkLaw μ B n hn : ProbabilityMeasure (D 1 ℝ)) :
        Measure (D 1 ℝ)).real {f | u < ⨆ s, f s} ≤
      ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).real
        {ω | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ (walk ω i : ℝ)} := by
  have hnpos : 0 < n := by
    by_contra hn0
    have hz : n = 0 := by omega
    exact hn (by simp [hz, LocallyFinite.sizeEvent_zero])
  have hB : 0 < B n := h.pos n hnpos
  let A : Set (Fin n → ℕ) :=
    {v | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ ((((stepWord v).take i).sum : ℤ) : ℝ)}
  let E : Set (ℕ → ℕ) :=
    {ω | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ (walk ω i : ℝ)}
  have hsub : BGW.StableTrees.DiscreteBridge.vecPath B n ⁻¹' {f | u < ⨆ s, f s} ⊆ A := by
    intro v hv
    change u < ⨆ s, BGW.StableTrees.DiscreteBridge.vecPath B n v s at hv
    obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup hv
    let i := ⌊(n : ℝ) * (t : ℝ)⌋₊
    have hin : i ≤ n := Nat.floor_le_of_le
      (mul_le_of_le_one_right (Nat.cast_nonneg n) t.2.2)
    have hvalue : u * B n ≤ ((((stepWord v).take i).sum : ℤ) : ℝ) := by
      apply le_of_lt
      apply (lt_div_iff₀ hB).mp
      have heval : BGW.StableTrees.DiscreteBridge.vecPath B n v t =
          ((((stepWord v).take ⌊(n : ℝ) * (t : ℝ)⌋₊).sum : ℤ) : ℝ) / B n := by
        simp only [BGW.StableTrees.DiscreteBridge.vecPath, BGW.Skorokhod.stepPath,
          BGW.Skorokhod.coe_mk, stepWord, List.length_ofFn]
      rw [heval] at ht
      exact ht
    have hi : 1 ≤ i := by
      by_contra hzero
      have hiz : i = 0 := by omega
      rw [hiz] at hvalue
      have hnonpos : u * B n ≤ 0 := by simpa using hvalue
      exact (not_le_of_gt (mul_pos hu hB)) hnonpos
    exact ⟨i, hi, hin, hvalue⟩
  have hE : E = (fun ω (i : Fin n) => ω i) ⁻¹' A := by
    ext ω
    constructor
    · rintro ⟨i, hi, hin, hw⟩
      exact ⟨i, hi, hin, by rwa [walk_eq_sum_take ω hin] at hw⟩
    · rintro ⟨i, hi, hin, hw⟩
      exact ⟨i, hi, hin, by rwa [walk_eq_sum_take ω hin]⟩
  have hreal : ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).real E =
      ((BGW.StableTrees.DiscreteBridge.offspringVec μ n)[|countExcursions n]).real A := by
    rw [measureReal_def, hE, ← Measure.map_apply (by fun_prop)
      (Set.to_countable _).measurableSet, cond_stepsLaw_hittingTime_map_counts,
      countForestCodes_one, ← measureReal_def]
    rfl
  change _ ≤ ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).real E
  rw [hreal]
  rw [BGW.StableTrees.DiscreteBridge.exactWalkLaw, ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply (BGW.StableTrees.DiscreteBridge.measurable_vecPath B n)
      (isOpen_lt continuous_const (lipschitzWith_one_iSup zero_le_one).continuous).measurableSet,
    BGW.StableTrees.DiscreteBridge.coe_conditionedVecOrJunk μ n _
      (BGW.StableTrees.DiscreteBridge.offspringVec_countExcursions_ne_zero hn)]
  exact measureReal_mono hsub

/-- There is an unbounded sequence of admissible sizes on the lattice of the offspring law. -/
private lemma exists_admissible_seq (h : StableDomain μ α B) :
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧ ∀ k, BGW.StableTrees.Admissible μ (q k) := by
  obtain ⟨N, hN⟩ := Attraction.sizeProb_pos_iff h
  let d := Scalar.latticeSpan μ
  have hd : 1 ≤ d := Scalar.latticeSpan_pos h.critical h.nondegenerate
  let q : ℕ → ℕ := fun k => 1 + d * (N + k + 1)
  have hbound (k : ℕ) : N + k + 1 ≤ q k := by
    have := Nat.mul_le_mul_right (N + k + 1) hd
    dsimp [q]
    omega
  refine ⟨q, ?_, ?_⟩
  · apply tendsto_atTop_mono (fun k => ?_) tendsto_id
    exact (by omega : k ≤ N + k + 1).trans (hbound k)
  · intro k
    apply (hN (q k) (by have := hbound k; omega)).2
    refine ⟨(N + k + 1 : ℕ), ?_⟩
    dsimp [q, d]
    ring

/-- Portmanteau transfers a uniform conditioned-walk bound to the strict excursion-supremum tail. -/
private lemma levyExcLaw_sup_lt_real_le (h : StableDomain μ α B) {C₁ C₂ δ : ℝ}
    (hC₁ : 0 < C₁)
    (H : ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ,
      stepsLaw μ {ω | hittingTime 1 ω = n} ≠ 0 →
      ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).real
        {ω | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ (walk ω i : ℝ)} ≤
          C₁ * Real.exp (-C₂ * u ^ δ)) :
    ∀ {u : ℝ}, 0 < u →
      (levyExcLaw α : Measure (D 1 ℝ)).real {f | u < ⨆ s, f s} ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨q, hqtop, hq⟩ := exists_admissible_seq h
  let w : VervaatIto.DiscreteWitness α := ⟨μ, B, h, q, hqtop, hq⟩
  have hlim := VervaatIto.tendsto_exactWalkLaw_vervaatImage h.alpha_mem w
  rw [VervaatIto.vervaatImage_eq_levyExcLaw h.alpha_mem] at hlim
  have hlim' : Tendsto (fun k => BGW.StableTrees.DiscreteBridge.exactWalkLaw μ B (q k) (hq k))
      atTop (𝓝 (levyExcLaw α)) := by simpa only [w] using hlim
  intro u hu
  let O : Set (D 1 ℝ) := {f | u < ⨆ s, f s}
  let R : ℝ := C₁ * Real.exp (-C₂ * u ^ δ)
  have hO : IsOpen O := isOpen_lt continuous_const
    (lipschitzWith_one_iSup zero_le_one).continuous
  have hb := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim' hO
  have hk (k : ℕ) :
      ((BGW.StableTrees.DiscreteBridge.exactWalkLaw μ B (q k) (hq k) :
        ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) O ≤ ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    apply (exactWalkLaw_sup_lt_real_le h (hq k) hu).trans
    apply H u hu.le (q k)
    rw [stepsLaw_hittingTime_one_mass]
    exact hq k
  have hli : atTop.liminf (fun k =>
      ((BGW.StableTrees.DiscreteBridge.exactWalkLaw μ B (q k) (hq k) :
        ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) O) ≤ ENNReal.ofReal R :=
    calc
      _ ≤ atTop.liminf (fun _ : ℕ => ENNReal.ofReal R) :=
        Filter.liminf_le_liminf (Eventually.of_forall hk)
      _ = _ := by simp
  have hmass : (levyExcLaw α : Measure (D 1 ℝ)) O ≤ ENNReal.ofReal R := hb.trans hli
  change (levyExcLaw α : Measure (D 1 ℝ)).real O ≤ R
  rw [measureReal_def]
  calc
    ((levyExcLaw α : Measure (D 1 ℝ)) O).toReal ≤ (ENNReal.ofReal R).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    _ = R := ENNReal.toReal_ofReal (by dsimp [R]; positivity)

/-- The assumed walk bound at `u` majorizes the bridge-supremum tail at `2u`. -/
private lemma bridgeSupTail_two_mul_le (h : StableDomain μ α B) {C₁ C₂ δ : ℝ}
    (hC₁ : 0 < C₁)
    (H : ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ,
      stepsLaw μ {ω | hittingTime 1 ω = n} ≠ 0 →
      ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).real
        {ω | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ (walk ω i : ℝ)} ≤
          C₁ * Real.exp (-C₂ * u ^ δ))
    {u : ℝ} (hu : 0 < u) :
    bridgeSupTail α (2 * u) ≤ C₁ * Real.exp (-C₂ * u ^ δ) := by
  calc
    bridgeSupTail α (2 * u) ≤ (levyExcLaw α : Measure (D 1 ℝ)).real
        {f | 2 * u ≤ ⨆ s, f s} := remark14_le_proof h.alpha_mem (by positivity)
    _ ≤ (levyExcLaw α : Measure (D 1 ℝ)).real {f | u < ⨆ s, f s} := by
      apply measureReal_mono ?_ (measure_ne_top _ _)
      intro f hf
      change 2 * u ≤ ⨆ s, f s at hf
      change u < ⨆ s, f s
      linarith
    _ ≤ _ := levyExcLaw_sup_lt_real_le h hC₁ H hu

/-- Real powers with strictly smaller exponents are asymptotically negligible. -/
private lemma isLittleO_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun u : ℝ => u ^ a) =o[atTop] fun u => u ^ b := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu hzero
    exact (Real.rpow_pos_of_pos hu b).ne' hzero |>.elim
  · apply (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simpa only [neg_sub] using Real.rpow_sub hu a b

/-- The exponent with a positive leading power dominates lower powers and every fixed logarithmic
power. -/
private lemma tendsto_dominant_exp {C₂ c p a b : ℝ} (hC₂ : 0 < C₂)
    (ha : 0 < a) (hab : a < b) :
    Tendsto (fun u : ℝ => C₂ * u ^ b - c * u ^ a + p * Real.log u) atTop atTop := by
  have hp := isLittleO_rpow_of_lt hab
  have hlog : (fun u : ℝ => Real.log u) =o[atTop] fun u => u ^ b :=
    (isLittleO_log_rpow_atTop ha).trans hp
  have hd : (fun u : ℝ => C₂ * u ^ b) ~[atTop] fun u => C₂ * u ^ b := IsEquivalent.refl
  have he : (fun u : ℝ => C₂ * u ^ b - c * u ^ a + p * Real.log u) ~[atTop]
      fun u => C₂ * u ^ b := by
    convert (hd.sub_isLittleO (hp.const_mul_left c |>.const_mul_right hC₂.ne')).add_isLittleO
      (hlog.const_mul_left p |>.const_mul_right hC₂.ne') using 1
  exact he.symm.tendsto_atTop ((tendsto_rpow_atTop (ha.trans hab)).const_mul_atTop hC₂)

/-- A model with exponent `a` cannot eventually be bounded by an exponential with a larger
exponent `b`, irrespective of a fixed real power prefactor. -/
private lemma not_eventually_model_le {K c p C₁ C₂ a b : ℝ} (hK : 0 < K) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (ha : 0 < a) (hab : a < b) :
    ¬ ∀ᶠ u : ℝ in atTop,
      K * (2 * u) ^ p * Real.exp (-c * (2 * u) ^ a) ≤ C₁ * Real.exp (-C₂ * u ^ b) := by
  intro H
  have he := tendsto_dominant_exp (C₂ := C₂) (c := c * (2 : ℝ) ^ a) (p := p) hC₂ ha hab
  have hbig : ∀ᶠ u : ℝ in atTop,
      Real.log C₁ - Real.log (K * (2 : ℝ) ^ p) <
        C₂ * u ^ b - c * (2 : ℝ) ^ a * u ^ a + p * Real.log u :=
    he.eventually_gt_atTop _
  have hf : ∀ᶠ u : ℝ in atTop, False := by
    filter_upwards [H, eventually_gt_atTop (0 : ℝ), hbig] with u hu hupos hE
    have hpow : (2 * u) ^ p = (2 : ℝ) ^ p * u ^ p := Real.mul_rpow (by norm_num) hupos.le
    have hpowa : (2 * u) ^ a = (2 : ℝ) ^ a * u ^ a := Real.mul_rpow (by norm_num) hupos.le
    have hleft : 0 < K * (2 * u) ^ p * Real.exp (-c * (2 * u) ^ a) := by positivity
    have hlog := Real.log_le_log hleft hu
    rw [hpow, hpowa, show -c * ((2 : ℝ) ^ a * u ^ a) = -(c * 2 ^ a) * u ^ a by ring] at hlog
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
      Real.log_mul (by positivity) (by positivity : (2 : ℝ) ^ p * u ^ p ≠ 0),
      Real.log_mul (by positivity : (2 : ℝ) ^ p ≠ 0) (by positivity : (u : ℝ) ^ p ≠ 0),
      Real.log_rpow hupos, Real.log_mul hC₁.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
    rw [Real.log_mul hK.ne' (by positivity : (2 : ℝ) ^ p ≠ 0)] at hE
    nlinarith [hE, hlog]
  exact hf.exists.elim fun _ h => h

/-- The absolute gamma prefactor in Corollary 13 is positive. -/
private lemma abs_gamma_pos {a : ℝ} (ha : 1 < a) : 0 < |Real.Gamma (-1 / a)| := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hx : -1 / a ≠ 0 := by positivity
  have hrec := Real.Gamma_add_one hx
  have hp : 0 < Real.Gamma (1 - 1 / a) :=
    Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one ha0).mpr ha))
  have hne : Real.Gamma (-1 / a) ≠ 0 := by
    intro hz
    rw [show -1 / a + 1 = 1 - 1 / a by ring, hz, mul_zero] at hrec
    linarith
  exact abs_pos.mpr hne

end Remark14Optimal

/-- Remark 14 (`rem:rayleigh`): the exponent `α / (α - 1)` is optimal in Theorem 9. -/
theorem remark14_optimal_proof (h : StableDomain μ α B) {δ : ℝ} (hδ : α / (α - 1) < δ) :
    ¬ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ,
      stepsLaw μ {ω | hittingTime 1 ω = n} ≠ 0 →
      ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).real
          {ω | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ (walk ω i : ℝ)} ≤ C₁ * Real.exp (-C₂ * u ^ δ) := by
  rintro ⟨C₁, C₂, hC₁, hC₂, H⟩
  have hα := h.alpha_mem
  have ha : 0 < α / (α - 1) := div_pos (zero_lt_one.trans hα.1) (sub_pos.mpr hα.1)
  have hb (u : ℝ) (hu : 0 < u) :
      bridgeSupTail α (2 * u) ≤ C₁ * Real.exp (-C₂ * u ^ δ) :=
    Remark14Optimal.bridgeSupTail_two_mul_le h hC₁ H hu
  by_cases hα2 : α < 2
  · let K : ℝ := (1 / 2) * (|Real.Gamma (-1 / α)| / Real.Gamma (-α) *
      (α ^ ((4 * α - 1) / (2 * α - 2)) / Real.sqrt (2 * Real.pi * (α - 1))))
    let p : ℝ := -((2 + α) * (2 * α - 1) / (2 * (α - 1)))
    let c : ℝ := (α - 1) * α ^ (-α / (α - 1))
    have hK : 0 < K := by
      have h₁ := Remark14Optimal.abs_gamma_pos hα.1
      have h₂ := gamma_neg_pos_of_one_lt_lt_two hα.1 hα2
      have h₃ : 0 < Real.sqrt (2 * Real.pi * (α - 1)) :=
        Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hα.1))
      dsimp [K]
      exact mul_pos (by norm_num) (mul_pos (div_pos h₁ h₂)
        (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hα.1) _) h₃))
    have hmodel_nonneg (u : ℝ) (hu : 0 < u) : 0 ≤ bridgeSupEquivalent α (2 * u) := by
      have h₁ := Remark14Optimal.abs_gamma_pos hα.1
      have h₂ := gamma_neg_pos_of_one_lt_lt_two hα.1 hα2
      have h₃ : 0 < Real.sqrt (2 * Real.pi * (α - 1)) :=
        Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hα.1))
      unfold bridgeSupEquivalent
      exact (mul_pos (mul_pos (mul_pos (div_pos h₁ h₂)
        (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hα.1) _) h₃))
        (Real.rpow_pos_of_pos (by positivity) _)) (Real.exp_pos _)).le
    have h2top : Tendsto (fun u : ℝ => 2 * u) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    obtain ⟨φ, hφ, hφeq⟩ :=
      ((corollary13_proof hα.1 hα2).comp_tendsto h2top).exists_eq_mul
    have hφhalf : ∀ᶠ u : ℝ in atTop, (1 / 2 : ℝ) ≤ φ u :=
      (hφ.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)).mono fun _ h => h.le
    have hmodel : ∀ᶠ u : ℝ in atTop,
        (1 / 2) * bridgeSupEquivalent α (2 * u) ≤ bridgeSupTail α (2 * u) := by
      filter_upwards [hφhalf, hφeq, eventually_gt_atTop (0 : ℝ)] with u hφu heq hu
      change bridgeSupTail α (2 * u) = φ u * bridgeSupEquivalent α (2 * u) at heq
      rw [heq]
      exact mul_le_mul_of_nonneg_right hφu (hmodel_nonneg u hu)
    apply Remark14Optimal.not_eventually_model_le (K := K) (c := c) (p := p)
      hK hC₁ hC₂ ha hδ
    filter_upwards [hmodel, eventually_gt_atTop (0 : ℝ)] with u hm hu
    calc
      K * (2 * u) ^ p * Real.exp (-c * (2 * u) ^ (α / (α - 1))) =
          (1 / 2) * bridgeSupEquivalent α (2 * u) := by
        simp only [K, p, c, bridgeSupEquivalent]
        ring_nf
      _ ≤ bridgeSupTail α (2 * u) := hm
      _ ≤ _ := hb u hu
  · have hαeq : α = 2 := le_antisymm hα.2 (le_of_not_gt hα2)
    subst α
    apply Remark14Optimal.not_eventually_model_le (K := 1) (c := 1) (p := 0) (a := 2)
      zero_lt_one hC₁ hC₂ zero_lt_two (by norm_num at hδ ⊢; exact hδ)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    calc
      (1 : ℝ) * (2 * u) ^ (0 : ℝ) * Real.exp (-1 * (2 * u) ^ (2 : ℝ)) =
          bridgeSupTail 2 (2 * u) := by
        rw [Remark14.bridgeSupTail_two (by positivity : 0 ≤ 2 * u)]
        norm_num
      _ ≤ _ := hb u hu

end StableBGWTailBounds
