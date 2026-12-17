/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.TreeTransfer
import StableBGWTailBounds.Proofs.ForestTransfer
import StableBGWTailBounds.Proofs.Theorem4
import BGW.StableTrees.Scalar.ForestDegreeTails

/-!
# Proof of Corollary 19

If `n μ([p_n, ∞)) → ∞` and `n μ([q_n, ∞)) → 0`, then the maximum outdegree of a size-conditioned
tree lies in `[p_n, q_n]` with probability tending to one.
-/

public section

open Filter MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite BGW.Probability
open scoped ENNReal Topology

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

private theorem one_le_maxDegree_of_two_le_size {t : PlaneTree} (ht : 2 ≤ t.size) :
    1 ≤ t.maxDegree := by
  by_contra hmax
  have hzero : t.maxDegree = 0 := by omega
  have hsum : t.degrees.sum = 0 := by
    apply List.sum_eq_zero_iff.mpr
    intro d hd
    exact Nat.eq_zero_of_le_zero
      ((BGW.Probability.WordStatistics.le_listMaxDegree_of_mem hd).trans_eq hzero)
  have hsize := t.sum_degrees_add_one
  omega

private theorem maxDegree_lt_iff_le_ceil_sub_one (t : PlaneTree) {x : ℝ} (hx : 0 < x) :
    (t.maxDegree : ℝ) < x ↔ t.maxDegree ≤ ⌈x⌉₊ - 1 := by
  have hceil : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr hx
  constructor
  · intro hd
    have hle : t.maxDegree + 1 ≤ ⌈x⌉₊ := Nat.add_one_le_ceil_iff.mpr hd
    omega
  · intro hd
    apply Nat.add_one_le_ceil_iff.mp
    omega

private theorem ici_ceil (x : ℝ) : Set.Ici ⌈x⌉₊ = {k : ℕ | x ≤ (k : ℝ)} := by
  ext k
  exact Nat.ceil_le

private theorem condTreeLaw_real_eq_one_forest (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) :
    (condTreeLaw μ n).real A =
      ((forestLaw μ 1)[|{F | forestSize F = n}]).real {F | F 0 ∈ A} := by
  have hsize : {F : Fin 1 → PlaneTree | forestSize F = n} = {F | F 0 ∈ {t | t.size = n}} := by
    ext F
    simp [forestSize]
  have hinter : {F : Fin 1 → PlaneTree | forestSize F = n} ∩ {F | F 0 ∈ A} =
      {F | F 0 ∈ ({t | t.size = n} ∩ A)} := by
    ext F
    simp [forestSize]
  rw [condTreeLaw, measureReal_def, measureReal_def, cond_apply MeasurableSet.of_discrete,
    cond_apply MeasurableSet.of_discrete, hinter, hsize, forestLaw_one_apply,
    forestLaw_one_apply]

/-- Corollary 19 (`cor:cor1`), obtained from the one-tree maximum-degree tail bounds. -/
theorem corollary19_proof (h : StableDomain μ α B) (hap : Aperiodic μ) {p q : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ => n * μ.toMeasure.real {k : ℕ | p n ≤ k}) atTop atTop)
    (hq : Tendsto (fun n : ℕ => n * μ.toMeasure.real {k : ℕ | q n ≤ k}) atTop (𝓝 0)) :
    Tendsto (fun n => (condTreeLaw μ n).real {t | p n ≤ t.maxDegree ∧ (t.maxDegree : ℝ) ≤ q n})
      atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun n => μ.toMeasure.real {k : ℕ | p n ≤ k}
  let s : ℕ → ℝ := fun n => μ.toMeasure.real {k : ℕ | q n ≤ k}
  let E : ℕ → Set PlaneTree := fun n =>
    {t | p n ≤ t.maxDegree ∧ (t.maxDegree : ℝ) ≤ q n}
  let L : ℕ → Set PlaneTree := fun n => {t | (t.maxDegree : ℝ) < p n}
  let U : ℕ → Set PlaneTree := fun n => {t | q n < (t.maxDegree : ℝ)}
  have hspan : Scalar.latticeSpan μ = 1 :=
    latticeSpan_eq_one_of_aperiodic h.critical h.nondegenerate hap
  have hB1 : 0 < B 1 := h.pos 1 le_rfl
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := theorem4_proof h hap
    (M := (B 1)⁻¹) (inv_pos.mpr hB1)
  have hb' (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hna : Admissible μ n) :
      (condTreeLaw μ n).real {t | t.maxDegree ≤ k} ≤
          C₁ * Real.exp (-C₂ * n * μ.toMeasure.real (Set.Ici (k + 1))) ∧
        (condTreeLaw μ n).real {t | k ≤ t.maxDegree} ≤
          C₁ * n * μ.toMeasure.real (Set.Ici k) := by
    have hfrontier : ((1 : ℕ) : ℝ) ≤ (B 1)⁻¹ * B n := by
      rw [Nat.cast_one, ← inv_mul_cancel₀ hB1.ne']
      exact mul_le_mul_of_nonneg_left (h.monotone hn) (inv_nonneg.mpr hB1.le)
    have hsizeSet : {F : Fin 1 → PlaneTree | forestSize F = n} =
        {F | F 0 ∈ {t | t.size = n}} := by
      ext F
      simp [forestSize]
    have hsize : forestLaw μ 1 {F | forestSize F = n} ≠ 0 := by
      rw [hsizeSet, forestLaw_one_apply]
      exact hna
    have hbk := hb n k hn hk 1 le_rfl hfrontier hsize
    have hle := condTreeLaw_real_eq_one_forest μ n {t | t.maxDegree ≤ k}
    have hge := condTreeLaw_real_eq_one_forest μ n {t | k ≤ t.maxDegree}
    have hleSet : {F : Fin 1 → PlaneTree | F 0 ∈ {t | t.maxDegree ≤ k}} =
        {F | forestMaxDegree F ≤ k} := by
      ext F
      simp [forestMaxDegree]
    have hgeSet : {F : Fin 1 → PlaneTree | F 0 ∈ {t | k ≤ t.maxDegree}} =
        {F | k ≤ forestMaxDegree F} := by
      ext F
      simp [forestMaxDegree]
    rw [hleSet] at hle
    rw [hgeSet] at hge
    rw [hle, hge]
    exact hbk
  have hp_r : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop atTop := by
    simpa [r] using hp
  have hq_s : Tendsto (fun n : ℕ => (n : ℝ) * s n) atTop (𝓝 0) := by
    simpa [s] using hq
  have harg : Tendsto (fun n : ℕ => C₂ * (n : ℝ) * r n) atTop atTop := by
    simpa only [mul_assoc] using hp_r.const_mul_atTop hC₂
  have hexp : Tendsto (fun n : ℕ => C₁ * Real.exp (-C₂ * (n : ℝ) * r n)) atTop (𝓝 0) := by
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg).const_mul C₁
    rw [mul_zero] at he
    simpa only [Function.comp_apply, neg_mul] using he
  have hlinear : Tendsto (fun n : ℕ => C₁ * (n : ℝ) * s n) atTop (𝓝 0) := by
    have hl := hq_s.const_mul C₁
    rw [mul_zero] at hl
    simpa only [mul_assoc] using hl
  have hlower : Tendsto (fun n : ℕ =>
      1 - (C₁ * Real.exp (-C₂ * (n : ℝ) * r n) + C₁ * (n : ℝ) * s n)) atTop (𝓝 1) := by
    convert tendsto_const_nhds.sub (hexp.add hlinear) using 1
    simp
  obtain ⟨N, hN⟩ := Attraction.sizeProb_pos_iff h
  have hadm : ∀ᶠ n : ℕ in atTop, Admissible μ n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    apply (admissible_iff μ n).mpr
    apply (hN n hn).mpr
    rw [hspan]
    exact one_dvd _
  let _ : IsProbabilityMeasure (bgwLaw μ) :=
    isProbabilityMeasure_bgwLaw h.critical h.nondegenerate
  have hevent : ∀ᶠ n : ℕ in atTop,
      1 - (C₁ * Real.exp (-C₂ * (n : ℝ) * r n) + C₁ * (n : ℝ) * s n) ≤
          (condTreeLaw μ n).real (E n) ∧
        (condTreeLaw μ n).real (E n) ≤ 1 := by
    filter_upwards [hadm, eventually_ge_atTop 2,
      hq_s.eventually_lt_const zero_lt_one] with n hn hn2 hsmall
    let _ : IsProbabilityMeasure (condTreeLaw μ n) := cond_isProbabilityMeasure hn
    have hq0 : 0 ≤ q n := by
      by_contra hqneg
      have hqset : {k : ℕ | q n ≤ (k : ℝ)} = Set.univ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (le_of_not_ge hqneg).trans (Nat.cast_nonneg k)
      have hsone : s n = 1 := by simp [s, hqset, measureReal_def]
      rw [hsone, mul_one] at hsmall
      have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    have hL : (condTreeLaw μ n).real (L n) ≤
        C₁ * Real.exp (-C₂ * (n : ℝ) * r n) := by
      by_cases hp0 : p n ≤ 0
      · have hLE : L n = ∅ := by
          ext t
          simp only [L, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact not_lt_of_ge (hp0.trans (Nat.cast_nonneg t.maxDegree))
        rw [hLE]
        simp only [measureReal_empty]
        positivity
      · have hppos : 0 < p n := lt_of_not_ge hp0
        let k := ⌈p n⌉₊ - 1
        have hLE : L n = {t | t.maxDegree ≤ k} := by
          ext t
          exact maxDegree_lt_iff_le_ceil_sub_one t hppos
        by_cases hk0 : k = 0
        · have hempty : {t | t.size = n} ∩ L n = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro t ht
            have htmax : t.maxDegree = 0 := by
              have htL : t ∈ L n := ht.2
              rw [hLE] at htL
              change t.maxDegree ≤ k at htL
              omega
            have htNNReal : t.size = n := ht.1
            have htge : 2 ≤ t.size := by omega
            have := one_le_maxDegree_of_two_le_size htge
            omega
          have hzero : (condTreeLaw μ n).real (L n) = 0 := by
            rw [condTreeLaw, measureReal_def, cond_apply MeasurableSet.of_discrete, hempty]
            simp
          rw [hzero]
          positivity
        · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hk1 : k + 1 = ⌈p n⌉₊ := by
            dsimp [k]
            have : 1 ≤ ⌈p n⌉₊ := Nat.one_le_ceil_iff.mpr hppos
            omega
          rw [hLE]
          have hbk := (hb' n k (by omega) hk hn).1
          rw [hk1, ici_ceil] at hbk
          exact hbk
    have hU : (condTreeLaw μ n).real (U n) ≤ C₁ * (n : ℝ) * s n := by
      let k := ⌊q n⌋₊ + 1
      have hUU : U n ⊆ {t | k ≤ t.maxDegree} := by
        intro t ht
        change q n < (t.maxDegree : ℝ) at ht
        change k ≤ t.maxDegree
        have hlt : ⌊q n⌋₊ < t.maxDegree := (Nat.floor_lt hq0).mpr ht
        dsimp [k]
        omega
      calc
        (condTreeLaw μ n).real (U n) ≤ (condTreeLaw μ n).real {t | k ≤ t.maxDegree} :=
          measureReal_mono hUU
        _ ≤ C₁ * (n : ℝ) * μ.toMeasure.real (Set.Ici k) := (hb' n k (by omega) (by simp [k]) hn).2
        _ ≤ C₁ * (n : ℝ) * s n := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply measureReal_mono _ (measure_ne_top _ _)
          intro d hd
          change k ≤ d at hd
          change q n ≤ (d : ℝ)
          have hkd : ⌊q n⌋₊ < d := by dsimp [k] at hd; omega
          exact (Nat.lt_of_floor_lt hkd).le
    have hcomp : (E n)ᶜ = L n ∪ U n := by
      ext t
      simp only [E, L, U, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_and_or,
        not_le]
    have hprob : (condTreeLaw μ n).real (E n)ᶜ ≤
        C₁ * Real.exp (-C₂ * (n : ℝ) * r n) + C₁ * (n : ℝ) * s n := by
      calc
        (condTreeLaw μ n).real (E n)ᶜ ≤
            (condTreeLaw μ n).real (L n) + (condTreeLaw μ n).real (U n) := by
          rw [hcomp]
          exact measureReal_union_le _ _
        _ ≤ C₁ * Real.exp (-C₂ * (n : ℝ) * r n) + C₁ * (n : ℝ) * s n :=
          add_le_add hL hU
    have hreal := measureReal_compl (μ := condTreeLaw μ n) (s := E n) MeasurableSet.of_discrete
    rw [probReal_univ] at hreal
    constructor
    · linarith
    · exact measureReal_le_one
  change Tendsto (fun n => (condTreeLaw μ n).real (E n)) atTop (𝓝 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
    (hevent.mono fun _ hn => hn.1) (hevent.mono fun _ hn => hn.2)

end StableBGWTailBounds
