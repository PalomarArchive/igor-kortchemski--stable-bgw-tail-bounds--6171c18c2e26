/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
public import BGW.LocallyFinite.Survival
public import BGW.Spine.GenerationSizeBias
import StableBGWTailBounds.Proofs.TreeTransfer
import BGW.LocallyFinite.Normalization
import BGW.LocallyFinite.ForestHeight
import BGW.LocallyFinite.SurvivalBridges
import BGW.Tree.BranchingOff

/-!
# Transfer for the survival probability and the surviving tree

Links `heightTail`, the generations of the surviving tree and the branching count along its spine
with the survival probability, Kesten's tree and the branching law used in the library `BGW`.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.Survival BGW.Spine
open scoped ENNReal

namespace StableBGWTailBounds

variable {μ : PMF ℕ}

/-- The library's finiteness criterion, for a critical law with `μ 1 ≠ 1`. -/
theorem ae_finiteVertices (hc : IsCritical μ) (h1 : μ 1 ≠ 1) :
    ∀ᵐ T ∂bienaymeLaw μ.toMeasure, FiniteVertices T := by
  refine ae_finiteVertices_bienaymeLaw μ.toMeasure ?_ ?_
  · rw [← LocallyFinite.offspringMean]
    exact ((isCritical_iff_offspringMean_eq_one μ).mp hc).le
  · rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]

/-- `P_μ(H ≥ n)` is the library's survival probability. -/
theorem heightTail_eq (hc : IsCritical μ) (h1 : μ 1 ≠ 1) (n : ℕ) :
    heightTail μ n = survivalProb μ n := by
  rw [heightTail, survivalProb, measureReal_def, measureReal_def, bgwLaw_apply]
  congr 1
  apply measure_congr
  filter_upwards [ae_finiteVertices hc h1] with T hT
  obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT
  apply propext
  rw [PlaneTree.toLocallyFinite_injective.mem_set_image, Set.mem_compl_iff,
    toLocallyFinite_mem_extinctBy_iff, not_lt]
  rfl

/-- `P_μ(Z_n > 0)` is the library's survival probability. -/
theorem bgwLaw_generation_pos (hc : IsCritical μ) (h1 : μ 1 ≠ 1) (n : ℕ) :
    (bgwLaw μ).real {t | 0 < t.generationSize n} = survivalProb μ n := by
  rw [← heightTail_eq hc h1, heightTail]
  congr 1
  ext t
  exact PlaneTree.generationSize_pos_iff t n

theorem offspringMean_ne_zero (hc : IsCritical μ) : offspringMean μ.toMeasure ≠ 0 := by
  rw [(isCritical_iff_offspringMean_eq_one μ).mp hc]
  exact one_ne_zero

theorem offspringMean_ne_top (hc : IsCritical μ) : offspringMean μ.toMeasure ≠ ⊤ := by
  rw [(isCritical_iff_offspringMean_eq_one μ).mp hc]
  exact ENNReal.one_ne_top

/-- The first component of the surviving tree has the library's law of Kesten's tree. -/
theorem survivingTreeLaw_map_fst (hc : IsCritical μ) :
    (survivingTreeLaw μ hc).map Prod.fst =
      Spine.treeLaw μ.toMeasure (offspringMean_ne_zero hc) (offspringMean_ne_top hc) := rfl

private theorem prune_val_of_present (f : Offspring) (u : Address) (h : Present (prune f) u) :
    (prune f).val u = f u := by
  induction u generalizing f with
  | nil => rfl
  | cons j u ih =>
    obtain ⟨h1, h2, h3⟩ := (present_cons _ _ _).mp h
    rw [degree_prune] at h2
    rw [child_prune, ite_eq_left ⟨h1, h2⟩] at h3
    change pruneRaw f (j :: u) = _
    rw [pruneRaw, ite_eq_left ⟨h1, h2⟩]
    exact ih _ h3

private theorem spineAddress_length (x : ℕ → Spine.SpineStep) (n : ℕ) :
    (Spine.spineAddress x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Spine.spineAddress, ih]

private theorem spineVertex_eq (x : ℕ → Spine.SpineStep) (T : LocallyFinite.Tree) (n : ℕ) :
    spineVertex (T, fun n => (x n).1.2) n = Spine.spineAddress x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Spine.spineAddress, ← ih]
    simp [spineVertex, List.range_succ]

private theorem spinalTree_val_spine (x : ℕ → Spine.SpineStep) (f : Offspring) (n : ℕ) :
    (Spine.spinalTree x f).val (Spine.spineAddress x n) = (x n).1.1 := by
  rw [Spine.spinalTree, prune_val_of_present _ _ (Spine.present_spineAddress x f n),
    Spine.spinalField, spineAddress_length, ite_eq_left rfl]

private theorem infinitePi_map_fin {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (g : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (fun x (i : Fin g) => x i) =
      Measure.pi fun _ : Fin g => ν := by
  symm
  apply Measure.pi_eq
  intro s hs
  classical
  let t : ℕ → Set E := fun i => if h : i < g then s ⟨i, h⟩ else Set.univ
  have ht : ∀ i, MeasurableSet (t i) := by
    intro i
    by_cases h : i < g
    · simpa [t, h] using hs ⟨i, h⟩
    · simp [t, h]
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : ℕ → E) (i : Fin g) => x i) ⁻¹' Set.univ.pi s =
      Set.pi (Finset.range g) t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h i hi
      simpa [t, hi] using h ⟨i, hi⟩
    · intro h i
      simpa [t, i.isLt] using h i i.isLt
  rw [hpre, Measure.infinitePi_pi _ (fun i _ => ht i), Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [t]

private theorem measurableSet_spineVertex_eq (n : ℕ) (u : List ℕ) :
    MeasurableSet {T : LocallyFinite.Tree × (ℕ → ℕ) | spineVertex T n = u} := by
  induction n generalizing u with
  | zero => simp [spineVertex]
  | succ n ih =>
    have hs (T : LocallyFinite.Tree × (ℕ → ℕ)) :
        spineVertex T (n + 1) = spineVertex T n ++ [T.2 n] := by
      simp [spineVertex, List.range_succ]
    simp only [hs]
    cases u using List.reverseRecOn with
    | nil => simp
    | append_singleton v j =>
      have he : {T : LocallyFinite.Tree × (ℕ → ℕ) | spineVertex T n ++ [T.2 n] = v ++ [j]} =
          {T | spineVertex T n = v} ∩ {T | T.2 n = j} := by
        ext T
        simp
      rw [he]
      have hm : Measurable (fun T : LocallyFinite.Tree × (ℕ → ℕ) => T.2 n) := by fun_prop
      exact (ih v).inter (hm (measurableSet_singleton j))

private theorem measurable_val_spineVertex (n : ℕ) :
    Measurable (fun T : LocallyFinite.Tree × (ℕ → ℕ) => T.1.val (spineVertex T n)) := by
  apply measurable_to_countable'
  intro k
  have he : (fun T : LocallyFinite.Tree × (ℕ → ℕ) => T.1.val (spineVertex T n)) ⁻¹' {k} =
      ⋃ u : List ℕ, {T | spineVertex T n = u} ∩ {T | T.1.val u = k} := by
    ext T
    simp
  rw [he]
  refine MeasurableSet.iUnion fun u => (measurableSet_spineVertex_eq n u).inter ?_
  have hm : Measurable (fun T : LocallyFinite.Tree × (ℕ → ℕ) => T.1.val u) :=
    (measurable_pi_apply u).comp (measurable_subtype_coe.comp measurable_fst)
  exact hm (measurableSet_singleton k)

theorem measurable_survivingBranchCount (g : ℕ) :
    Measurable (fun T : LocallyFinite.Tree × (ℕ → ℕ) => survivingBranchCount T g) := by
  unfold survivingBranchCount
  exact Finset.measurable_fun_sum _ fun l _ =>
    (measurable_of_countable fun k : ℕ => k - 1).comp (measurable_val_spineVertex l)

/-- The branching count along the spine has the library's branching law: a sum of `g` independent
size-biased variables, each minus one. -/
theorem survivingTreeLaw_map_branchCount (hc : IsCritical μ) (g : ℕ) :
    (survivingTreeLaw μ hc).map (fun T => survivingBranchCount T g) =
      spineBranchingLaw μ hc g := by
  have h0 := offspringMean_ne_zero hc
  have ht := offspringMean_ne_top hc
  have hj : Measurable (fun z : (ℕ → SpineStep) × Offspring =>
      (spinalTree z.1 z.2, fun n => (z.1 n).1.2)) := by
    apply measurable_spinalTree.prodMk
    apply Measurable.of_eval
    intro n
    fun_prop
  have hcount (z : (ℕ → SpineStep) × Offspring) :
      survivingBranchCount (spinalTree z.1 z.2, fun n => (z.1 n).1.2) g =
        ∑ i : Fin g, ((z.1 i).1.1 - 1) := by
    rw [survivingBranchCount, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [spineVertex_eq, spinalTree_val_spine]
  have hd : Measurable (fun p : SpineStep => p.1.1) := by fun_prop
  have hs : Measurable (fun x : Fin g → ℕ => ∑ i, (x i - 1)) := by fun_prop
  have hr : Measurable (fun (x : ℕ → SpineStep) (i : Fin g) => x i) := by fun_prop
  have hdd : Measurable (fun (x : Fin g → SpineStep) (i : Fin g) => (x i).1.1) := by fun_prop
  change (jointLaw μ.toMeasure h0 ht).map _ = _
  rw [jointLaw, Measure.map_map (measurable_survivingBranchCount g) hj]
  have hcomp : ((fun T => survivingBranchCount T g) ∘
      fun z : (ℕ → SpineStep) × Offspring => (spinalTree z.1 z.2, fun n => (z.1 n).1.2)) =
      ((fun x : Fin g → ℕ => ∑ i, (x i - 1)) ∘ (fun x i => (x i).1.1) ∘
        fun (x : ℕ → SpineStep) (i : Fin g) => x i) ∘ Prod.fst := by
    funext z
    exact hcount z
  rw [hcomp, ← Measure.map_map (hs.comp (hdd.comp hr)) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul, ← Measure.map_map hs (hdd.comp hr),
    ← Measure.map_map hdd hr, infinitePi_map_fin, Measure.pi_map_pi (fun _ => hd.aemeasurable)]
  unfold spineBranchingLaw
  dsimp only
  congr 2
  funext i
  rw [← spineStepLaw_map_fst μ.toMeasure h0 ht, PMF.toMeasure_map _ _ hd]

end StableBGWTailBounds
