/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.TreeTransfer
import StableBGWTailBounds.Proofs.CodingTransfer
import BGW.StableTrees.Scalar.ReverseLexSupremumTail

/-!
# Proof of Theorem 17

The combined library coding-supremum estimate, transported to the paper's coding orders and
conditioned events.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite
open scoped ENNReal

namespace StableBGWTailBounds

private theorem cond_real_le_of_inter_subset (μ : PMF ℕ) (n : ℕ) (A E : Set PlaneTree)
    (hn : bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0)
    (hsub : sizeEvent n ∩ (PlaneTree.toLocallyFinite '' A) ⊆
      sizeEvent n ∩ (PlaneTree.toLocallyFinite '' E)) :
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real (PlaneTree.toLocallyFinite '' A) ≤
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real (PlaneTree.toLocallyFinite '' E) := by
  simp only [measureReal_def, ProbabilityTheory.cond_apply (measurableSet_sizeEvent n)]
  apply ENNReal.toReal_mono
  · exact ENNReal.mul_ne_top (by simp [hn]) (measure_ne_top _ _)
  · gcongr

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

/-- Theorem 17 (`thm:coding`): tail of the maxima of the three coding paths of a size-conditioned
tree. -/
theorem theorem17_proof (h : StableDomain μ α B) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ o : VertexOrder, ∀ u : ℝ, 0 ≤ u →
      ∀ n : ℕ, Admissible μ n →
        (condTreeLaw μ n).real {t | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ (codingPath o t i : ℝ)} ≤
          C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨C₁, C₂, h₁, h₂, H⟩ :=
    Scalar.exists_exactSizeAllCodingSupremum_tail_bounds h hδ hδα
  refine ⟨C₁, C₂, h₁, h₂, fun o u hu n hn => ?_⟩
  have hn' := (admissible_iff μ n).mp hn
  rw [condTreeLaw_real]
  cases o with
  | lex =>
    refine le_trans (cond_real_le_of_inter_subset μ n _ _ hn' ?_) (H n u hn' hu).1
    rintro T ⟨hsize, t, ⟨i, hi, hin, hxi⟩, rfl⟩
    have hts : t.size = n := (toLocallyFinite_mem_sizeEvent_iff t n).mp hsize
    exact ⟨hsize, t, ⟨i, hin.trans_eq hts.symm, by rwa [codingPath_lex] at hxi⟩, rfl⟩
  | rev =>
    refine le_trans (cond_real_le_of_inter_subset μ n _ _ hn' ?_) (H n u hn' hu).2.1
    rintro T ⟨hsize, t, ⟨i, hi, hin, hxi⟩, rfl⟩
    have hts : t.size = n := (toLocallyFinite_mem_sizeEvent_iff t n).mp hsize
    exact ⟨hsize, t, ⟨i, hin.trans_eq hts.symm, by rwa [codingPath_rev] at hxi⟩, rfl⟩
  | bfs =>
    refine le_trans (cond_real_le_of_inter_subset μ n _ _ hn' ?_) (H n u hn' hu).2.2
    rintro T ⟨hsize, t, ⟨i, hi, hin, hxi⟩, rfl⟩
    have hts : t.size = n := (toLocallyFinite_mem_sizeEvent_iff t n).mp hsize
    have hit : i ≤ t.size := hin.trans_eq hts.symm
    exact ⟨hsize, t, ⟨i, hit, by rwa [codingPath_bfs t i hit] at hxi⟩, rfl⟩

end StableBGWTailBounds
