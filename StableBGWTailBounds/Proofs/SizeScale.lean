/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
public import BGW.StableTrees.Scalar.HeightTailCutting
import BGW.Analysis.RegularVariation.Consequences
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import StableBGWTailBounds.Proofs.TreeTransfer
import StableBGWTailBounds.Proofs.SurvivingTransfer
import BGW.StableTrees.ExcursionLifetime
import BGW.StableTrees.ForestLocalLimitAsymptotics
import BGW.StableTrees.ForestLocalLimitTail
import BGW.StableTrees.DiscreteForestPrefixMass
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Comparison of the size and height scales

Uniform comparisons between the total-progeny quantile `sizeScale` and the inverse stable
normalizer, together with the positivity of the size scale.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite Filter Set
open scoped ENNReal Topology

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

/-- The normalization constant in `sizeScale` is strictly smaller than one. -/
theorem stableDomain_mul_stableDensity_zero_lt_one (h : StableDomain μ α B) :
    α * Scalar.stableDensity α 0 < 1 := by
  have hα0 : 0 < α := zero_lt_one.trans h.alpha_mem.1
  let r := 1 - 1 / α
  have hr0 : 0 < r := by
    dsimp [r]
    rw [sub_pos, div_lt_one hα0]
    exact h.alpha_mem.1
  have hrhalf : r ≤ 1 / 2 := by
    dsimp [r]
    have hi : 1 / 2 ≤ 1 / α := by
      rw [div_le_div_iff₀ (by norm_num) hα0]
      convert h.alpha_mem.2 using 1 <;> ring
    linarith
  have hr1 : r ≤ 1 := by
    dsimp [r]
    have hi : 0 ≤ 1 / α := by positivity
    linarith
  have hanti : Real.Gamma (1 / 2) ≤ Real.Gamma r :=
    Real.Gamma_strictAntiOn_Ioc.antitoneOn
      ⟨hr0, hr1⟩ (by norm_num) hrhalf
  have hone : (1 : ℝ) < Real.Gamma (1 / 2) := by
    rw [← Real.Gamma_one]
    exact Real.Gamma_strictAntiOn_Ioc (by norm_num) (by norm_num) (by norm_num)
  have hGamma : 1 < Real.Gamma r := hone.trans_le hanti
  rw [stableDensity_zero_eq_inv_theta_gamma h.alpha_mem]
  have hαne : α ≠ 0 := hα0.ne'
  have hGne : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr0).ne'
  change α * (1 / (α * Real.Gamma r)) < 1
  rw [show α * (1 / (α * Real.Gamma r)) = 1 / Real.Gamma r by field_simp]
  exact (div_lt_one (Real.Gamma_pos_of_pos hr0)).mpr hGamma

/-- The normalization constant in `sizeScale` is positive. -/
theorem stableDomain_mul_stableDensity_zero_pos (h : StableDomain μ α B) :
    0 < α * Scalar.stableDensity α 0 :=
  mul_pos (zero_lt_one.trans h.alpha_mem.1) (Scalar.stableDensity_zero_pos h.alpha_mem)

private theorem bgwLaw_univ (h : StableDomain μ α B) : bgwLaw μ Set.univ = 1 := by
  rw [bgwLaw_apply]
  have hae := ae_finiteVertices h.critical h.nondegenerate
  calc
    _ = bienaymeLaw μ.toMeasure Set.univ := by
      apply measure_congr
      filter_upwards [hae] with T hT
      obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT
      simp
    _ = 1 := measure_univ

private theorem sizeTail_nat (h : StableDomain μ α B) (n : ℕ) :
    (bgwLaw μ).real {t | (n : ℝ) ≤ (t.size : ℝ)} = forestTail μ 1 n := by
  rw [measureReal_def, bgwLaw_apply, forestTail_one_eq_sizeGe h.critical h.nondegenerate,
    measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [ae_finiteVertices h.critical h.nondegenerate] with T hT
  obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT
  apply propext
  rw [PlaneTree.toLocallyFinite_injective.mem_set_image]
  change ((n : ℝ) ≤ (t.size : ℝ) ↔ t.toLocallyFinite ∈ Attraction.sizeGeEvent n)
  exact_mod_cast (DiscreteForest.toLocallyFinite_mem_sizeGe t n).symm

private theorem sizeScaleSet_nonempty (h : StableDomain μ α B) (x : ℝ) :
    {y : ℝ | 0 ≤ y ∧ (bgwLaw μ).real {t | y ≤ (t.size : ℝ)} ≤
      α * Scalar.stableDensity α 0 / max x 1}.Nonempty := by
  obtain ⟨C, hC, htail⟩ := forestTail_le h
  let p := α * Scalar.stableDensity α 0 / max x 1
  have hp : 0 < p := div_pos (stableDomain_mul_stableDensity_zero_pos h)
    (lt_of_lt_of_le zero_lt_one (le_max_right x 1))
  obtain ⟨N, hN⟩ := (Scalar.tendsto_atTop h).eventually_ge_atTop (C / p + 1) |>.exists
  let n := max 1 N
  have hn : 1 ≤ n := le_max_left _ _
  have hBn : C / p < B n := by
    have hge := hN.trans (h.monotone (le_max_right 1 N))
    have hpos : 0 < C / p + 1 := by positivity
    exact lt_of_lt_of_le (by linarith) hge
  refine ⟨n, Nat.cast_nonneg n, ?_⟩
  rw [sizeTail_nat h]
  have hle := htail 1 n hn
  have hBpos : 0 < B n := h.pos n hn
  rw [Nat.cast_one, one_div] at hle
  apply hle.trans
  rw [show C * (B n)⁻¹ = C / B n by simp [div_eq_mul_inv], div_le_iff₀ hBpos]
  have := (div_lt_iff₀ hp).mp hBn
  nlinarith

private theorem sizeTail_mono (h : StableDomain μ α B) (y z : ℝ) (hyz : y ≤ z) :
    (bgwLaw μ).real {t | z ≤ (t.size : ℝ)} ≤
      (bgwLaw μ).real {t | y ≤ (t.size : ℝ)} := by
  let _ : IsProbabilityMeasure (bgwLaw μ) := ⟨bgwLaw_univ h⟩
  apply measureReal_mono
  · intro t ht
    exact hyz.trans ht
  · exact measure_ne_top _ _

private theorem exists_pos_le_of_finite {N : ℕ} (f : ℕ → ℝ)
    (hf : ∀ n < N, 0 < f n) : ∃ c : ℝ, 0 < c ∧ ∀ n < N, c ≤ f n := by
  by_cases hN : N = 0
  · subst N
    exact ⟨1, one_pos, by simp⟩
  · obtain ⟨n, hn, hmin⟩ := Finset.exists_min_image (Finset.range N) f
      (Finset.nonempty_range_iff.mpr hN)
    refine ⟨f n, hf n (Finset.mem_range.mp hn), fun k hk => ?_⟩
    exact hmin k (Finset.mem_range.mpr hk)

private theorem exists_nat_sizeTail_lower (h : StableDomain μ α B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ α * Scalar.stableDensity α 0 ∧
      ∀ n : ℕ, 1 ≤ n → c / B n ≤ forestTail μ 1 n := by
  let p := α * Scalar.stableDensity α 0
  have hp : 0 < p := stableDomain_mul_stableDensity_zero_pos h
  have ht := treeTail_asymp h
  have hev : ∀ᶠ n : ℕ in atTop, p / 2 < B n * forestTail μ 1 n :=
    ht.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_pos_le_of_finite
    (fun n => B (max 1 n) * forestTail μ 1 (max 1 n)) (fun n _ =>
      mul_pos (h.pos _ (le_max_left _ _)) (DiscreteForest.forestTail_pos μ h.critical h.nondegenerate _))
  let c := min (p / 4) (c₀ / 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcp : c ≤ p := (min_le_left _ _).trans (by linarith)
  refine ⟨c, hc, hcp, fun n hn => ?_⟩
  have hBn := h.pos n hn
  rw [div_le_iff₀ hBn]
  by_cases hnN : n < N
  · have hmn : max 1 n = n := max_eq_right hn
    have h0 := hc₀le n hnN
    rw [hmn] at h0
    have hcle : c ≤ c₀ / 2 := min_le_right _ _
    nlinarith
  · have hge := (hN n (le_of_not_gt hnN)).le
    have hcle : c ≤ p / 4 := min_le_left _ _
    nlinarith

open BGW.StableTrees.Attraction BGW.StableTrees.Scalar BGW.Analysis.RegularVariation in
/-- A global Potter bound for the inverse normalizer, with any exponent above `α`. -/
private theorem exists_inverseNorming_ratio_le {αplus : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hαplus : α < αplus) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, 0 < y → y ≤ x →
      (inverseNorming a x : ℝ) ≤
        K * (x / y) ^ αplus * (inverseNorming a y : ℝ) := by
  have hα : 0 < α := zero_lt_one.trans h.alpha_mem.1
  let p : ℝ := 1 / αplus
  have hp : 0 < p := one_div_pos.mpr (hα.trans hαplus)
  have hρ : 0 ≤ 1 / α := (one_div_pos.mpr hα).le
  have hαplus0 : 0 < αplus := hα.trans hαplus
  have hδ : 0 < 1 / α - p := by
    dsimp [p]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hα hαplus)
  obtain ⟨C, hC, hpC⟩ := (regularlyVaryingSeq h).exists_potter_global
    h.monotone h.pos hρ hδ
  let D : ℝ := max C 1
  have hD : 1 ≤ D := le_max_right _ _
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hCD : C ≤ D := le_max_left _ _
  let K : ℝ := 4 * (2 * D) ^ αplus
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun x y hy hyx => ?_⟩
  have hx : 0 < x := hy.trans_le hyx
  let j : ℕ := inverseNorming a y
  have hj : 1 ≤ j := one_le_inverseNorming a y
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have haj : y ≤ a j := le_norming_inverseNorming_of_stableDomain h y
  let r : ℝ := (2 * D * (x / y)) ^ (1 / p)
  have hr : 1 ≤ r := by
    dsimp [r]
    apply Real.one_le_rpow _ (one_div_pos.mpr hp).le
    conv_lhs => rw [← one_mul (1 : ℝ)]
    apply mul_le_mul _ _ (by norm_num) (by positivity)
    · nlinarith
    · rw [le_div_iff₀ hy, one_mul]
      exact hyx
  let q : ℕ := ⌈r⌉₊
  have hq : 1 ≤ q := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hr)
  have hrq : r ≤ (q : ℝ) := Nat.le_ceil r
  have hqr : (q : ℝ) ≤ 2 * r := by
    apply Nat.ceil_le_two_mul
    linarith
  let m : ℕ := 2 * q * j
  have hjm : j ≤ m := by
    dsimp [m]
    nlinarith only [hj, hq]
  have hm : 1 ≤ m := hj.trans hjm
  have hpr : ((m : ℝ) / j) ^ p * a j ≤ C * a m := by
    simpa only [p, sub_sub_cancel] using (hpC j m hj hjm).2
  have hrm : r ≤ (m : ℝ) / j := by
    rw [le_div_iff₀ hjR]
    dsimp [m]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hrq hjR.le]
  have hm_rpow : r ^ p ≤ ((m : ℝ) / j) ^ p :=
    Real.rpow_le_rpow (zero_le_one.trans hr) hrm hp.le
  have hrpow : r ^ p = 2 * D * (x / y) := by
    dsimp [r]
    rw [← Real.rpow_mul (by positivity)]
    simp [hp.ne']
  have hcross : x ≤ a m := by
    have htwo : 2 * D * x = 2 * D * (x / y) * y := by
      field_simp
    have hbig : 2 * D * x ≤ D * a m := by
      calc
        2 * D * x = 2 * D * (x / y) * y := htwo
        _ = r ^ p * y := by rw [hrpow]
        _ ≤ ((m : ℝ) / j) ^ p * a j := by gcongr
        _ ≤ C * a m := hpr
        _ ≤ D * a m := mul_le_mul_of_nonneg_right hCD (h.pos m hm).le
    nlinarith
  have him : inverseNorming a x ≤ m := inverseNorming_le hm hcross
  have hpinv : 1 / p = αplus := by simp [p]
  have hmr : (m : ℝ) ≤ 4 * r * j := by
    dsimp [m]
    push_cast
    nlinarith only [hqr, hjR]
  calc
    (inverseNorming a x : ℝ) ≤ m := by exact_mod_cast him
    _ ≤ 4 * r * j := hmr
    _ = K * (x / y) ^ αplus * j := by
      rw [show r = (2 * D * (x / y)) ^ αplus by rw [← hpinv],
        Real.mul_rpow (by positivity) (by positivity)]
      ring

private theorem inverseNorming_ratio (h : StableDomain μ α B) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, 0 < y → y ≤ x →
      (Scalar.inverseNorming B x : ℝ) ≤
        K * (x / y) ^ (α + 1) * (Scalar.inverseNorming B y : ℝ) :=
  exists_inverseNorming_ratio_le h (by linarith)

private theorem inverseNorming_mono (h : StableDomain μ α B) {x y : ℝ} (hxy : x ≤ y) :
    Scalar.inverseNorming B x ≤ Scalar.inverseNorming B y :=
  Scalar.inverseNorming_le (Scalar.one_le_inverseNorming B _)
    (hxy.trans (Scalar.le_norming_inverseNorming_of_stableDomain h _))

private theorem sizeScale_le_upper_index (h : StableDomain μ α B) {c C : ℝ}
    (_hc : 0 < c) (_hC : 0 < C)
    (htail : ∀ n : ℕ, 1 ≤ n → c / B n ≤ forestTail μ 1 n ∧ forestTail μ 1 n ≤ C / B n)
    {x : ℝ} (hx : 1 ≤ x) :
    sizeScale μ α x ≤ (Scalar.inverseNorming B (C / (α * Scalar.stableDensity α 0) * x) : ℝ) := by
  let p := α * Scalar.stableDensity α 0
  let k := Scalar.inverseNorming B (C / p * x)
  have hp : 0 < p := stableDomain_mul_stableDensity_zero_pos h
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hk : 1 ≤ k := Scalar.one_le_inverseNorming B _
  have hBk : C / p * x ≤ B k := Scalar.le_norming_inverseNorming_of_stableDomain h _
  have hmem : (k : ℝ) ∈ {y : ℝ | 0 ≤ y ∧ (bgwLaw μ).real {t | y ≤ (t.size : ℝ)} ≤
      p / max x 1} := by
    refine ⟨Nat.cast_nonneg k, ?_⟩
    rw [max_eq_left hx, sizeTail_nat h]
    apply (htail k hk).2.trans
    rw [div_le_iff₀ (h.pos k hk)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hx0]
    have hBk' : C * x / p ≤ B k := by convert hBk using 1; ring
    have hh := (div_le_iff₀ hp).mp hBk'
    nlinarith
  exact csInf_le ⟨0, fun z hz => hz.1⟩ hmem

private theorem lower_index_le_sizeScale_candidates (h : StableDomain μ α B) {c C K : ℝ}
    (hc : 0 < c) (hcp : c ≤ α * Scalar.stableDensity α 0) (hK : 0 < K)
    (htail : ∀ n : ℕ, 1 ≤ n → c / B n ≤ forestTail μ 1 n ∧ forestTail μ 1 n ≤ C / B n)
    (hratio : ∀ x y : ℝ, 0 < y → y ≤ x →
      (Scalar.inverseNorming B x : ℝ) ≤ K * (x / y) ^ (α + 1) *
        (Scalar.inverseNorming B y : ℝ))
    {x y : ℝ} (hx : 1 ≤ x)
    (hy : y ∈ {z : ℝ | 0 ≤ z ∧ (bgwLaw μ).real {t | z ≤ (t.size : ℝ)} ≤
      α * Scalar.stableDensity α 0 / max x 1}) :
    (Scalar.inverseNorming B x : ℝ) ≤
      (2 * K * ((α * Scalar.stableDensity α 0) / c) ^ (α + 1)) * y := by
  let p := α * Scalar.stableDensity α 0
  let n := ⌈y⌉₊
  have hp : 0 < p := stableDomain_mul_stableDensity_zero_pos h
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy1 : 1 ≤ y := by
    by_contra hnot
    have hylt : y < 1 := lt_of_not_ge hnot
    have heq : (bgwLaw μ).real {t | y ≤ (t.size : ℝ)} = 1 := by
      have he : {t : PlaneTree | y ≤ (t.size : ℝ)} = Set.univ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact hylt.le.trans (by exact_mod_cast t.size_pos)
      rw [he, measureReal_def, bgwLaw_univ h]
      simp
    have hy2 := hy.2
    rw [heq] at hy2
    have hplt : p / max x 1 < 1 := by
      rw [div_lt_one (lt_of_lt_of_le zero_lt_one (le_max_right x 1))]
      exact (stableDomain_mul_stableDensity_zero_lt_one h).trans_le (le_max_right x 1)
    linarith
  have hn : 1 ≤ n := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hy1)
  have hny : y ≤ n := Nat.le_ceil y
  have htail_le : forestTail μ 1 n ≤ p / x := by
    rw [← sizeTail_nat h]
    exact (sizeTail_mono h y n hny).trans (by simpa [max_eq_left hx] using hy.2)
  have hlo := (htail n hn).1.trans htail_le
  have hBn := h.pos n hn
  have hcross : c / p * x ≤ B n := by
    rw [div_le_iff₀ hBn] at hlo
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    have hlo' : c * x ≤ p * B n := by
      apply (le_div_iff₀ hx0).mp
      convert hlo using 1; ring
    nlinarith
  have hIn : Scalar.inverseNorming B (c / p * x) ≤ n :=
    Scalar.inverseNorming_le hn hcross
  have hcp0 : 0 < c / p * x := by positivity
  have hcx : c / p * x ≤ x := by
    have hcp1 : c / p ≤ 1 := (div_le_one hp).mpr hcp
    calc
      c / p * x ≤ 1 * x := mul_le_mul_of_nonneg_right hcp1 hx0.le
      _ = x := one_mul x
  have hr := hratio x (c / p * x) hcp0 hcx
  have hcalc : (Scalar.inverseNorming B x : ℝ) ≤ K * (p / c) ^ (α + 1) * n := by
    calc
      _ ≤ K * (x / (c / p * x)) ^ (α + 1) *
          (Scalar.inverseNorming B (c / p * x) : ℝ) := hr
      _ ≤ K * (p / c) ^ (α + 1) * n := by
        have hidentity : x / (c / p * x) = p / c := by field_simp
        rw [hidentity]
        gcongr
  have hceil : (n : ℝ) ≤ 2 * y := by
    have h1 : (n : ℝ) < y + 1 := Nat.ceil_lt_add_one hy.1
    linarith
  calc
    _ ≤ K * (p / c) ^ (α + 1) * n := hcalc
    _ ≤ K * (p / c) ^ (α + 1) * (2 * y) := by
      gcongr
    _ = (2 * K * (p / c) ^ (α + 1)) * y := by ring

/-- Lemma 22: the total-progeny quantile and the inverse stable normalizer are uniformly
comparable for every real argument. -/
theorem exists_sizeScale_comparable_inverseNorming (h : StableDomain μ α B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ,
      c * (Scalar.inverseNorming B x : ℝ) ≤ sizeScale μ α x ∧
        sizeScale μ α x ≤ C * (Scalar.inverseNorming B x : ℝ) := by
  let p := α * Scalar.stableDensity α 0
  obtain ⟨c, hc, hcp, hlo⟩ := exists_nat_sizeTail_lower h
  obtain ⟨C₀, hC₀, hhi₀⟩ := forestTail_le h
  have hp : 0 < p := stableDomain_mul_stableDensity_zero_pos h
  let C := max (2 * p) (C₀ + 1)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpC : p ≤ C := (by linarith [le_max_left (2 * p) (C₀ + 1)])
  have htail : ∀ n : ℕ, 1 ≤ n → c / B n ≤ forestTail μ 1 n ∧ forestTail μ 1 n ≤ C / B n := by
    intro n hn
    refine ⟨hlo n hn, (hhi₀ 1 n hn).trans ?_⟩
    simp only [Nat.cast_one, one_div] at *
    exact div_le_div_of_nonneg_right (by linarith [le_max_right (2 * p) (C₀ + 1)])
      (h.pos n hn).le
  obtain ⟨K, hK, hratio⟩ := inverseNorming_ratio h
  let q := C / p
  have hq : 1 ≤ q := (one_le_div hp).mpr hpC
  let M := 2 * K * (p / c) ^ (α + 1)
  let U := K * q ^ (α + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hcomp (x : ℝ) (hx : 1 ≤ x) :
      (1 / M) * (Scalar.inverseNorming B x : ℝ) ≤ sizeScale μ α x ∧
        sizeScale μ α x ≤ U * (Scalar.inverseNorming B x : ℝ) := by
    constructor
    · apply le_csInf (sizeScaleSet_nonempty h x)
      intro y hy
      have hy' := lower_index_le_sizeScale_candidates h hc hcp hK htail hratio hx hy
      have hxI : (Scalar.inverseNorming B x : ℝ) ≤ M * y := by
        simpa only [M, p] using hy'
      rw [show (1 / M) * (Scalar.inverseNorming B x : ℝ) =
        (Scalar.inverseNorming B x : ℝ) / M by ring, div_le_iff₀ hM]
      nlinarith
    · have hupper := sizeScale_le_upper_index h hc hC htail hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      have hqx : x ≤ q * x := by
        have := mul_le_mul_of_nonneg_right hq hx0.le
        nlinarith
      have hr := hratio (q * x) x hx0 hqx
      have hident : q * x / x = q := by field_simp
      rw [hident] at hr
      exact hupper.trans (by simpa only [U, q, p] using hr)
  let D := U * (Scalar.inverseNorming B 1 : ℝ)
  have hI1 : 0 < (Scalar.inverseNorming B 1 : ℝ) := by
    exact_mod_cast Scalar.one_le_inverseNorming B 1
  have hD : 0 < D := mul_pos hU hI1
  refine ⟨1 / M, D, one_div_pos.mpr hM, hD, fun x => ?_⟩
  by_cases hx : 1 ≤ x
  · refine ⟨(hcomp x hx).1, (hcomp x hx).2.trans ?_⟩
    dsimp only [D]
    have hIx : 0 ≤ (Scalar.inverseNorming B x : ℝ) := Nat.cast_nonneg _
    have hI1le : 1 ≤ (Scalar.inverseNorming B 1 : ℝ) := by
      exact_mod_cast Scalar.one_le_inverseNorming B 1
    have hUU : U ≤ U * (Scalar.inverseNorming B 1 : ℝ) := by
      calc
        U = U * 1 := (mul_one U).symm
        _ ≤ U * (Scalar.inverseNorming B 1 : ℝ) :=
          mul_le_mul_of_nonneg_left hI1le hU.le
    exact mul_le_mul_of_nonneg_right hUU hIx
  · have hx1 : x ≤ 1 := le_of_not_ge hx
    have hS : sizeScale μ α x = sizeScale μ α 1 := by
      unfold sizeScale
      rw [max_eq_right hx1]
      simp
    have hIle : Scalar.inverseNorming B x ≤ Scalar.inverseNorming B 1 :=
      inverseNorming_mono h hx1
    have hIx : 1 ≤ (Scalar.inverseNorming B x : ℝ) := by
      exact_mod_cast Scalar.one_le_inverseNorming B x
    constructor
    · rw [hS]
      calc
        (1 / M) * (Scalar.inverseNorming B x : ℝ) ≤
            (1 / M) * (Scalar.inverseNorming B 1 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr hM).le
          exact_mod_cast hIle
        _ ≤ sizeScale μ α 1 := (hcomp 1 le_rfl).1
    · calc
        sizeScale μ α x = sizeScale μ α 1 := hS
        _ ≤ U * (Scalar.inverseNorming B 1 : ℝ) := (hcomp 1 le_rfl).2
        _ ≤ D * (Scalar.inverseNorming B x : ℝ) := by
          dsimp only [D]
          have hnonneg : 0 ≤ U * (Scalar.inverseNorming B 1 : ℝ) := by positivity
          nlinarith

/-- Lemma 22: the total-progeny quantile is bounded below by one, hence is positive. -/
theorem one_le_sizeScale (h : StableDomain μ α B) (x : ℝ) : 1 ≤ sizeScale μ α x := by
  apply le_csInf (sizeScaleSet_nonempty h x)
  intro y hy
  by_contra hy1
  have hy0 : 0 ≤ y := hy.1
  have hylt : y < 1 := lt_of_not_ge hy1
  have htail : (bgwLaw μ).real {t | y ≤ (t.size : ℝ)} = 1 := by
    have he : {t : PlaneTree | y ≤ (t.size : ℝ)} = Set.univ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hylt.le.trans (by exact_mod_cast t.size_pos)
    rw [he]
    have hfin : bgwLaw μ Set.univ = 1 := by
      rw [bgwLaw_apply]
      have hae := ae_finiteVertices h.critical h.nondegenerate
      calc
        _ = bienaymeLaw μ.toMeasure Set.univ := by
          apply measure_congr
          filter_upwards [hae] with T hT
          obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT
          simp
        _ = 1 := measure_univ
    rw [measureReal_def, hfin]
    simp
  have hy2 := hy.2
  rw [htail] at hy2
  have hp_lt : α * Scalar.stableDensity α 0 / max x 1 < 1 := by
    rw [div_lt_one (lt_of_lt_of_le zero_lt_one (le_max_right x 1))]
    exact (stableDomain_mul_stableDensity_zero_lt_one h).trans_le (le_max_right x 1)
  linarith [hy2]

/-- The size scale is strictly positive under the stable-domain hypotheses. -/
theorem sizeScale_pos (h : StableDomain μ α B) (x : ℝ) : 0 < sizeScale μ α x :=
  zero_lt_one.trans_le (one_le_sizeScale h x)

/-- Reciprocal upper comparison for Lemma 23. -/
theorem exists_inv_sizeScale_le_inverseNorming (h : StableDomain μ α B) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ,
      1 / sizeScale μ α x ≤ D * (1 / (Scalar.inverseNorming B x : ℝ)) := by
  obtain ⟨c, C, hc, hC, hcomp⟩ := exists_sizeScale_comparable_inverseNorming h
  refine ⟨1 / c, one_div_pos.mpr hc, fun x => ?_⟩
  have hI : 0 < (Scalar.inverseNorming B x : ℝ) := by
    exact_mod_cast Scalar.one_le_inverseNorming B x
  calc
    1 / sizeScale μ α x ≤ 1 / (c * (Scalar.inverseNorming B x : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hc hI) (hcomp x).1
    _ = (1 / c) * (1 / (Scalar.inverseNorming B x : ℝ)) := by field_simp

/-- Reciprocal upper comparison in the opposite direction, for Lemma 22. -/
theorem exists_inv_inverseNorming_le_sizeScale (h : StableDomain μ α B) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ,
      1 / (Scalar.inverseNorming B x : ℝ) ≤ D * (1 / sizeScale μ α x) := by
  obtain ⟨c, C, hc, hC, hcomp⟩ := exists_sizeScale_comparable_inverseNorming h
  refine ⟨C, hC, fun x => ?_⟩
  have hI : 0 < (Scalar.inverseNorming B x : ℝ) := by
    exact_mod_cast Scalar.one_le_inverseNorming B x
  have hS : 0 < sizeScale μ α x := sizeScale_pos h x
  calc
    1 / (Scalar.inverseNorming B x : ℝ) =
        C * (1 / (C * (Scalar.inverseNorming B x : ℝ))) := by field_simp
    _ ≤ C * (1 / sizeScale μ α x) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact one_div_le_one_div_of_le hS (hcomp x).2

end StableBGWTailBounds
