/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
public import BGW.Spine.SurvivedGenerationTail
public import StableBGWTailBounds.Proofs.SurvivingTransfer
import StableBGWTailBounds.Proofs.TreeTransfer
import StableBGWTailBounds.Proofs.Remark25AuxTail
import BGW.StableTrees.StableLawAttraction

/-!
# Proof of Remark 25

Transfer between finite and locally finite trees, and auxiliary results for Remark 25.
-/

public section

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.StableTrees.Survival
open BGW.LocallyFinite
open scoped ENNReal Topology

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

/-- Finite plane trees realize precisely the locally finite trees with finitely many vertices. -/
theorem image_generation_pos (n : ℕ) :
    PlaneTree.toLocallyFinite '' {t | 0 < t.generationSize n} =
      survivalEvent n ∩ {T | FiniteVertices T} := by
  ext T
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, t.finiteVertices_toLocallyFinite⟩
    simpa [survivalEvent, PlaneTree.generationSize_toLocallyFinite] using ht
  · rintro ⟨hT, hfin⟩
    obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hfin
    exact ⟨t, by simpa [survivalEvent, PlaneTree.generationSize_toLocallyFinite] using hT, rfl⟩

/-- The push-forward of the finite-tree law is the finite-vertex part of the library's law. -/
theorem map_toLocallyFinite_bgwLaw_restrict (μ : PMF ℕ) :
    (bgwLaw μ).map PlaneTree.toLocallyFinite =
      (bienaymeLaw μ.toMeasure).restrict {T | FiniteVertices T} := by
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA, bgwLaw_apply,
    Measure.restrict_apply hA]
  congr 1
  rw [← range_toLocallyFinite, Set.image_preimage_eq_inter_range]

/-- Conditioning on a positive generation commutes with the finite-tree realization map. -/
theorem map_cond_bgwLaw_generation (hc : IsCritical μ) (h1 : μ 1 ≠ 1) (n : ℕ) :
    ((bgwLaw μ)[|{t | 0 < t.generationSize n}]).map PlaneTree.toLocallyFinite =
      (bienaymeLaw μ.toMeasure)[|survivalEvent n] := by
  have hfin : bienaymeLaw μ.toMeasure (survivalEvent n ∩ {T | FiniteVertices T}) =
      bienaymeLaw μ.toMeasure (survivalEvent n) := by
    rw [Set.inter_comm]
    exact Measure.measure_inter_eq_of_ae (ae_finiteVertices hc h1)
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA,
    cond_apply MeasurableSet.of_discrete, cond_apply (measurableSet_survivalEvent n)]
  have hmass : bgwLaw μ {t | 0 < t.generationSize n} =
      bienaymeLaw μ.toMeasure (survivalEvent n) := by
    rw [bgwLaw_apply, image_generation_pos, hfin]
  rw [hmass]
  congr 1
  rw [bgwLaw_apply, Set.image_inter PlaneTree.toLocallyFinite_injective,
    image_generation_pos]
  rw [Set.image_preimage_eq_inter_range, range_toLocallyFinite]
  have hsets : survivalEvent n ∩ {T | FiniteVertices T} ∩ (A ∩ {T | FiniteVertices T}) =
      {T | FiniteVertices T} ∩ (survivalEvent n ∩ A) := by
    ext T
    simp only [Set.mem_inter_iff]
    tauto
  rw [hsets]
  exact Measure.measure_inter_eq_of_ae (s := survivalEvent n ∩ A) (ae_finiteVertices hc h1)

/-- Size-biasing identifies a conditional normalized-generation mass with the reciprocal
expectation for the Kesten tree. -/
theorem condGeneration_real_eq_inverse (h : StableDomain μ α B) (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    ((bienaymeLaw μ.toMeasure)[|survivalEvent n]).real
        {T | Spine.survivedGeneration μ n T ≤ x} =
      ∫ T, Set.indicator {T | Spine.survivedGeneration μ n T ≤ x}
        (fun U => (Spine.survivedGeneration μ n U)⁻¹) T
        ∂Spine.treeLaw μ.toMeasure (offspringMean_ne_zero h.critical)
          (offspringMean_ne_top h.critical) := by
  let ν := bienaymeLaw μ.toMeasure
  let κ := Spine.treeLaw μ.toMeasure (offspringMean_ne_zero h.critical)
    (offspringMean_ne_top h.critical)
  let p := survivalProb μ n
  let A : Set LocallyFinite.Tree := {T | Spine.survivedGeneration μ n T ≤ x}
  let D : PlaneTree → ℝ≥0∞ := fun t =>
    if t.generationSize n = 0 then 0 else if p * (t.generationSize n : ℝ) ≤ x then
      (ENNReal.ofReal p * (t.generationSize n : ℝ≥0∞))⁻¹ else 0
  have hp : 0 < p := survivalProb_pos h.critical h.nondegenerate n
  have hm : offspringMean μ.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one μ).mp h.critical
  have hY : Measurable (Spine.survivedGeneration μ n) := by
    exact measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_generationSize n))
  have hA : MeasurableSet A := hY measurableSet_Iic
  have hD (T : LocallyFinite.Tree) : D (truncate n T) =
      ENNReal.ofReal (Set.indicator A
        (fun U => (Spine.survivedGeneration μ n U)⁻¹) T) := by
    have hg : (truncate n T).generationSize n = generationSize T n :=
      Spine.generationSize_truncate T le_rfl
    by_cases hz : generationSize T n = 0
    · simp [D, A, Spine.survivedGeneration, hg, hz, hx]
    · have hzpos : 0 < (generationSize T n : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hz
      by_cases hT : T ∈ A
      · have hTx : p * (generationSize T n : ℝ) ≤ x := hT
        simp only [D, hg, ite_eq_right hz, ite_eq_left hTx, Set.indicator_of_mem hT]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hp.le]
        simp only [Spine.survivedGeneration]
        exact (ENNReal.ofReal_inv_of_pos (mul_pos hp hzpos)).symm
      · have hTx : ¬p * (generationSize T n : ℝ) ≤ x := hT
        simp [D, hg, hz, hTx, Set.indicator_of_notMem hT]
  have hdensity := Spine.lintegral_truncate μ.toMeasure
    (offspringMean_ne_zero h.critical) (offspringMean_ne_top h.critical) n D
  simp only [hm, one_pow, one_mul] at hdensity
  have hordinary :
      (∫⁻ T, (generationSize T n : ℝ≥0∞) * D (truncate n T) ∂ν) =
        (ENNReal.ofReal p)⁻¹ * ν (survivalEvent n ∩ A) := by
    calc
      _ = ∫⁻ T, (ENNReal.ofReal p)⁻¹ *
          (survivalEvent n ∩ A).indicator (fun _ => 1) T ∂ν := by
        apply lintegral_congr
        intro T
        have hg : (truncate n T).generationSize n = generationSize T n :=
          Spine.generationSize_truncate T le_rfl
        by_cases hTx : p * (generationSize T n : ℝ) ≤ x
        · by_cases hz : generationSize T n = 0
          · simp [D, hg, hz, survivalEvent]
          · have hzpos : 0 < generationSize T n := Nat.pos_of_ne_zero hz
            have hEA : T ∈ survivalEvent n ∩ A := ⟨hzpos, hTx⟩
            simp only [D, hg, ite_eq_right hz, ite_eq_left hTx, Set.indicator_of_mem hEA, mul_one]
            have hg0 : (generationSize T n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hz
            have hgtop : (generationSize T n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
            calc
              (generationSize T n : ℝ≥0∞) *
                  (ENNReal.ofReal p * (generationSize T n : ℝ≥0∞))⁻¹ =
                  (ENNReal.ofReal p)⁻¹ * ((generationSize T n : ℝ≥0∞) *
                    (generationSize T n : ℝ≥0∞)⁻¹) := by
                      rw [ENNReal.mul_inv (Or.inr hgtop) (Or.inl ENNReal.ofReal_ne_top)]
                      ac_rfl
              _ = (ENNReal.ofReal p)⁻¹ := by rw [ENNReal.mul_inv_cancel hg0 hgtop, mul_one]
        · have hnot : T ∉ survivalEvent n ∩ A := by
            intro hT
            exact hTx hT.2
          simp [D, hg, hTx, Set.indicator_of_notMem hnot]
      _ = (ENNReal.ofReal p)⁻¹ * ν (survivalEvent n ∩ A) := by
        rw [lintegral_const_mul _ (measurable_const.indicator
          ((measurableSet_survivalEvent n).inter hA)),
          lintegral_indicator ((measurableSet_survivalEvent n).inter hA)]
        simp
  have hmass : ν (survivalEvent n) = ENNReal.ofReal p := by
    dsimp [ν, p]
    rw [survivalProb, ← survivalEvent_eq_compl_extinctBy, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change (ν[|survivalEvent n]).real A =
    ∫ T, Set.indicator A (fun U => (Spine.survivedGeneration μ n U)⁻¹) T ∂κ
  rw [integral_eq_lintegral_of_nonneg_ae]
  · rw [measureReal_def, cond_apply (measurableSet_survivalEvent n), hmass]
    have htree : (∫⁻ T, D (truncate n T) ∂κ) =
        ∫⁻ T, ENNReal.ofReal (Set.indicator A
          (fun U => (Spine.survivedGeneration μ n U)⁻¹) T) ∂κ := by
      apply lintegral_congr
      intro T
      rw [hD]
    rw [← htree, hdensity, hordinary]
  · filter_upwards [] with T
    by_cases hT : T ∈ A
    · simp only [Set.indicator_of_mem hT]
      exact inv_nonneg.mpr (by unfold Spine.survivedGeneration; positivity)
    · simp [Set.indicator_of_notMem hT]
  · exact (hY.inv.indicator hA).aestronglyMeasurable

/-- Remark 25 (`rem:CK`), first claim: small values of `Z_n` conditioned on survival. -/
theorem remark25_smallBall_proof (h : StableDomain μ α B) {β : ℝ} (hβ : 0 < β)
    (hβα : β < α - 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      ((bgwLaw μ)[|{t | 0 < t.generationSize n}]).real
        {t | heightTail μ n * t.generationSize n ≤ x} ≤ C * x ^ β := by
  obtain ⟨C, hC, H⟩ := Spine.exists_survivedGeneration_inverse_smallBall h
    (offspringMean_ne_zero h.critical) (offspringMean_ne_top h.critical)
    (β := β + 1) (by linarith) (by linarith)
  refine ⟨C, hC, fun n _hn x hx => ?_⟩
  let A : Set LocallyFinite.Tree := {T | Spine.survivedGeneration μ n T ≤ x}
  have hY : Measurable (Spine.survivedGeneration μ n) := by
    exact measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_generationSize n))
  have hA : MeasurableSet A := hY measurableSet_Iic
  have hpre : PlaneTree.toLocallyFinite ⁻¹' A =
      {t | heightTail μ n * t.generationSize n ≤ x} := by
    ext t
    simp [A, Spine.survivedGeneration, heightTail_eq h.critical h.nondegenerate,
      PlaneTree.generationSize_toLocallyFinite]
  calc
    ((bgwLaw μ)[|{t | 0 < t.generationSize n}]).real
        {t | heightTail μ n * t.generationSize n ≤ x} =
        ((bienaymeLaw μ.toMeasure)[|survivalEvent n]).real A := by
      rw [← hpre, measureReal_def, measureReal_def,
        ← map_cond_bgwLaw_generation h.critical h.nondegenerate,
        Measure.map_apply (measurable_of_countable _) hA]
    _ = ∫ T, Set.indicator A (fun U => (Spine.survivedGeneration μ n U)⁻¹) T
        ∂Spine.treeLaw μ.toMeasure (offspringMean_ne_zero h.critical)
          (offspringMean_ne_top h.critical) := condGeneration_real_eq_inverse h n hx
    _ ≤ C * x ^ (β + 1 - 1) := H n _hn x hx
    _ = C * x ^ β := by ring_nf

/-- Remark 25 (`rem:CK`, `eq:cvZ0`), second claim: Slack's conditional Laplace limit. -/
theorem remark25_laplace_proof (h : StableDomain μ α B) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun n : ℕ => ∫ t, Real.exp (-lam * (heightTail μ n * t.generationSize n))
        ∂(bgwLaw μ)[|{t | 0 < t.generationSize n}]) atTop
      (𝓝 (1 - lam / (1 + lam ^ (α - 1)) ^ (1 / (α - 1)))) := by
  apply (Spine.tendsto_condGeneration_laplace h hlam).congr
  intro n
  rw [← map_cond_bgwLaw_generation h.critical h.nondegenerate n]
  rw [integral_map (measurable_of_countable _).aemeasurable]
  · apply integral_congr_ae
    filter_upwards [] with t
    simp only [Spine.survivedGeneration, heightTail_eq h.critical h.nondegenerate,
      PlaneTree.generationSize_toLocallyFinite]
  · apply Measurable.aestronglyMeasurable
    exact (measurable_const.mul (measurable_const.mul
      ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
        (measurable_generationSize n)))).exp

/-- Remark 25 (`rem:CK`), third claim: existence and lower tail of the limiting law. -/
theorem remark25_limit_proof (hα : 1 < α) (hα2 : α ≤ 2) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Set.Iio 0) = 0 ∧
      (∀ lam : ℝ, 0 ≤ lam →
        ∫ z, Real.exp (-lam * z) ∂ν = 1 - lam / (1 + lam ^ (α - 1)) ^ (1 / (α - 1))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        C * x ^ (α - 1 + ε) ≤ ν.real (Set.Iic x) := by
  obtain ⟨μ, a, h⟩ := BGW.StableTrees.exists_stableDomain ⟨hα, hα2⟩
  obtain ⟨Q, -, hneg, hL⟩ := Remark25.exists_normalizedGenerationLaw_limit h
  have hL' : ∀ lam : ℝ, 0 ≤ lam →
      (∫ z, Real.exp (-lam * z) ∂(Q : Measure ℝ)) = Remark25.limitTransform (α - 1) lam := hL
  refine ⟨(Q : Measure ℝ), inferInstance, hneg, ?_, ?_⟩
  · intro lam hlam
    simpa [Remark25.limitTransform] using hL lam hlam
  · intro ε hε
    exact Remark25.exists_measureReal_Iic_lower (sub_pos.mpr hα) (by linarith) hneg hL' hε

/-- Remark 25 (`rem:CK`), fourth claim: optimality of the exponent `α - 1`. -/
theorem remark25_optimal_proof (h : StableDomain μ α B) {β : ℝ} (hβ : α - 1 < β) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      ((bgwLaw μ)[|{t | 0 < t.generationSize n}]).real
        {t | heightTail μ n * t.generationSize n ≤ x} ≤ C * x ^ β := by
  rintro ⟨C, H⟩
  obtain ⟨Q, hweak, hneg, hL⟩ := Remark25.exists_normalizedGenerationLaw_limit h
  let ε := (β - (α - 1)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hεβ : α - 1 + ε < β := by dsimp [ε]; linarith
  obtain ⟨D, hD, hlower⟩ := Remark25.exists_measureReal_Iic_lower
    (sub_pos.mpr h.alpha_mem.1) (by linarith [h.alpha_mem.2]) hneg hL hε
  have hprob (n : ℕ) (x : ℝ) :
      (Remark25.normalizedGenerationLaw h n : Measure ℝ).real (Set.Iic x) =
        ((bgwLaw μ)[|{t | 0 < t.generationSize n}]).real
          {t | heightTail μ n * t.generationSize n ≤ x} := by
    rw [Remark25.normalizedGenerationLaw_real h n _ measurableSet_Iic]
    let A : Set LocallyFinite.Tree := Spine.survivedGeneration μ n ⁻¹' Set.Iic x
    have hY : Measurable (Spine.survivedGeneration μ n) := by
      exact measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
        (measurable_generationSize n))
    have hA : MeasurableSet A := hY measurableSet_Iic
    change ((bienaymeLaw μ.toMeasure)[|survivalEvent n]).real A = _
    have hpre : PlaneTree.toLocallyFinite ⁻¹' A =
        {t | heightTail μ n * t.generationSize n ≤ x} := by
      ext t
      simp [A, Spine.survivedGeneration, heightTail_eq h.critical h.nondegenerate,
        PlaneTree.generationSize_toLocallyFinite]
    rw [← hpre, measureReal_def, measureReal_def,
      ← map_cond_bgwLaw_generation h.critical h.nondegenerate,
      Measure.map_apply (measurable_of_countable _) hA]
  have hport (x : ℝ) (hx : 0 ≤ x) :
      (Q : Measure ℝ).real (Set.Iio x) ≤ C * x ^ β := by
    have hCnonneg : 0 ≤ C * x ^ β :=
      measureReal_nonneg.trans (H 1 le_rfl x hx)
    have hshift : Tendsto (fun n => Remark25.normalizedGenerationLaw h (n + 1)) atTop (𝓝 Q) :=
      hweak.comp (tendsto_add_atTop_nat 1)
    have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hshift
      (G := Set.Iio x) isOpen_Iio
    have hb (n : ℕ) : (Remark25.normalizedGenerationLaw h (n + 1) : Measure ℝ) (Set.Iio x) ≤
        ENNReal.ofReal (C * x ^ β) := by
      calc
        _ ≤ (Remark25.normalizedGenerationLaw h (n + 1) : Measure ℝ) (Set.Iic x) :=
          measure_mono Set.Iio_subset_Iic_self
        _ = ENNReal.ofReal ((Remark25.normalizedGenerationLaw h (n + 1) : Measure ℝ).real
            (Set.Iic x)) := (ofReal_measureReal (measure_ne_top _ _)).symm
        _ = ENNReal.ofReal (((bgwLaw μ)[|{t | 0 < t.generationSize (n + 1)}]).real
            {t | heightTail μ (n + 1) * t.generationSize (n + 1) ≤ x}) := by rw [hprob]
        _ ≤ ENNReal.ofReal (C * x ^ β) :=
          ENNReal.ofReal_le_ofReal (H (n + 1) (by omega) x hx)
    have hlim : liminf (fun n =>
        (Remark25.normalizedGenerationLaw h (n + 1) : Measure ℝ) (Set.Iio x)) atTop ≤
          ENNReal.ofReal (C * x ^ β) :=
      liminf_le_of_frequently_le' (Frequently.of_forall hb)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hopen.trans hlim)
    rw [ENNReal.toReal_ofReal hCnonneg] at hreal
    exact hreal
  have hupper (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
      D * (x / 2) ^ (α - 1 + ε) ≤ C * x ^ β := by
    have hx2 : 0 ≤ x / 2 := by positivity
    have hx21 : x / 2 ≤ 1 := by linarith
    calc
      D * (x / 2) ^ (α - 1 + ε) ≤ (Q : Measure ℝ).real (Set.Iic (x / 2)) :=
        hlower (x / 2) hx2 hx21
      _ ≤ (Q : Measure ℝ).real (Set.Iio x) := by
        apply measureReal_mono _ (measure_ne_top _ _)
        intro z hz
        exact lt_of_le_of_lt hz (by linarith)
      _ ≤ C * x ^ β := hport x hx.le
  have hscaled (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
      D / 2 ^ (α - 1 + ε) ≤ C * x ^ (β - (α - 1 + ε)) := by
    have hu := hupper x hx hx1
    have hxγ : 0 < x ^ (α - 1 + ε) := Real.rpow_pos_of_pos hx _
    rw [Real.div_rpow hx.le (by norm_num), show x ^ β =
      x ^ (α - 1 + ε) * x ^ (β - (α - 1 + ε)) by
        rw [← Real.rpow_add hx]
        congr 1
        ring] at hu
    apply (mul_le_mul_iff_right₀ hxγ).mp
    convert hu using 1 <;> ring
  have hD2 : 0 < D / 2 ^ (α - 1 + ε) := div_pos hD (Real.rpow_pos_of_pos (by norm_num) _)
  have hzero : Tendsto (fun x : ℝ => C * x ^ (β - (α - 1 + ε))) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ht := hid.rpow_const_nhds_zero (show 0 < β - (α - 1 + ε) by linarith)
    simpa using ht.const_mul C
  have hev := hzero.eventually (Iio_mem_nhds hD2)
  obtain ⟨x, hxsmall, hx, hx1⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact (not_le_of_gt hxsmall) (hscaled x hx hx1.le)

end StableBGWTailBounds
