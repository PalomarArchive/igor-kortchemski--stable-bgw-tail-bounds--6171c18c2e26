/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
public import BGW.LocallyFinite.SizeConditioning

/-!
# Transfer between the two encodings of the tree law

Links the law `bgwLaw` on finite plane trees with the law of the Bienaymé–Galton–Watson tree used in
the library `BGW`.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite
open scoped ENNReal

namespace StableBGWTailBounds

/-- The mass of a set of finite trees is the mass of its image under the library's tree law. -/
theorem bgwLaw_apply (μ : PMF ℕ) (A : Set PlaneTree) :
    bgwLaw μ A = bienaymeLaw μ.toMeasure (PlaneTree.toLocallyFinite '' A) := by
  have hA : MeasurableSet (PlaneTree.toLocallyFinite '' A) :=
    ((Set.to_countable A).image _).measurableSet
  have hsub : PlaneTree.toLocallyFinite '' A ⊆ {T | FiniteVertices T} := by
    rintro T ⟨t, _, rfl⟩
    exact t.finiteVertices_toLocallyFinite
  have hrestrict : bienaymeLaw μ.toMeasure (PlaneTree.toLocallyFinite '' A) =
      (bienaymeLaw μ.toMeasure).restrict {T | FiniteVertices T}
        (PlaneTree.toLocallyFinite '' A) := by
    rw [Measure.restrict_apply hA, Set.inter_eq_left.mpr hsub]
  rw [hrestrict, bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hA, bgwLaw,
    Measure.sum_apply _ (MeasurableSet.of_discrete)]
  refine tsum_congr fun t => ?_
  rw [Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hA,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hw : (fun k => μ k) = fun d => μ.toMeasure {d} := by
    funext d
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton d)]
  have hi : A.indicator (1 : PlaneTree → ℝ≥0∞) t =
      (PlaneTree.toLocallyFinite '' A).indicator 1 t.toLocallyFinite := by
    classical
    simp only [Set.indicator_apply, PlaneTree.toLocallyFinite_injective.mem_set_image]
    rfl
  rw [hw, hi]

/-- The image of the trees of size `n` is the library's size event. -/
theorem image_size_eq (n : ℕ) :
    PlaneTree.toLocallyFinite '' {t | t.size = n} = sizeEvent n := by
  ext T
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (toLocallyFinite_mem_sizeEvent_iff t n).mpr ht
  · intro hT
    obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT.1
    exact ⟨t, (toLocallyFinite_mem_sizeEvent_iff t n).mp hT, rfl⟩

theorem bgwLaw_size (μ : PMF ℕ) (n : ℕ) :
    bgwLaw μ {t | t.size = n} = bienaymeLaw μ.toMeasure (sizeEvent n) := by
  rw [bgwLaw_apply, image_size_eq]

theorem admissible_iff (μ : PMF ℕ) (n : ℕ) :
    Admissible μ n ↔ bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 := by
  rw [Admissible, bgwLaw_size]

/-- The law of `t_n` and the library's conditioned law give the same mass to a set of trees. -/
theorem condTreeLaw_apply (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) :
    condTreeLaw μ n A =
      (bienaymeLaw μ.toMeasure)[|sizeEvent n] (PlaneTree.toLocallyFinite '' A) := by
  rw [condTreeLaw, cond_apply MeasurableSet.of_discrete, cond_apply (measurableSet_sizeEvent n),
    bgwLaw_size, bgwLaw_apply, Set.image_inter PlaneTree.toLocallyFinite_injective, image_size_eq]

theorem condTreeLaw_real (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) :
    (condTreeLaw μ n).real A =
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real (PlaneTree.toLocallyFinite '' A) := by
  rw [measureReal_def, measureReal_def, condTreeLaw_apply]

end StableBGWTailBounds
