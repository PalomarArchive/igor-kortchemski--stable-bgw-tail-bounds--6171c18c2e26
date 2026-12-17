/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Proofs.SizeScale
import StableBGWTailBounds.Proofs.TreeTransfer
import StableBGWTailBounds.Proofs.SurvivingTransfer
import BGW.StableTrees.Scalar.HeightTailCutting
import BGW.Spine.FiniteGeneration
import BGW.Tree.BranchingOff
import BGW.Tree.Fringe
import Mathlib.Data.List.GetD

/-!
# Proof of Lemma 22

The height-and-branching estimate transported from the library's inverse normalizer to the
size scale.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite Filter Set
open BGW.Spine BGW.StableTrees.Survival BGW.PlaneTree
open scoped ENNReal Topology BigOperators

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

private theorem path_lt_degree (t : PlaneTree) {v : List ℕ} (hv : v ∈ t.vertices)
    (l : Fin v.length) : v.getD l 0 < t.degreeAt (v.take l) := by
  have hvV : t.IsVertex v := (mem_vertices_iff t v).mp hv
  have hprefix : t.IsVertex (v.take l) := by
    apply IsVertex.prefix (u := v.take l) (v := v.drop l)
    simpa using hvV
  obtain ⟨s, hs⟩ := hprefix
  have hnext : t.IsVertex (v.take (l.val + 1)) := by
    apply IsVertex.prefix (u := v.take (l.val + 1)) (v := v.drop (l.val + 1))
    simpa using hvV
  have htake : v.take l ++ [v.getD l 0] = v.take (l.val + 1) := by
    rw [List.getD_eq_getElem _ _ l.isLt]
    exact List.take_concat_get' v l l.isLt
  have hchild : t.IsVertex (v.take l ++ [v.getD l 0]) := by rwa [htake]
  have hc := (isVertex_append_singleton_iff hs (v.getD l 0)).mp hchild
  simpa only [degreeAt_of_fringe hs] using hc

private theorem child_mem_vertices (t : PlaneTree) {v : List ℕ} (hv : v ∈ t.vertices)
    (l : Fin v.length) {c : ℕ} (hc : c < t.degreeAt (v.take l)) :
    v.take l ++ [c] ∈ t.vertices := by
  have hvV : t.IsVertex v := (mem_vertices_iff t v).mp hv
  have hprefix : t.IsVertex (v.take l) := by
    apply IsVertex.prefix (u := v.take l) (v := v.drop l)
    simpa using hvV
  obtain ⟨s, hs⟩ := hprefix
  apply (mem_vertices_iff t _).mpr
  apply (isVertex_append_singleton_iff hs c).mpr
  simpa only [degreeAt_of_fringe hs] using hc

/-- Lemma 22: off-spine children are counted by `branchingOff` at a genuine vertex. -/
theorem branchCount_eq_branchingOff (t : PlaneTree) {v : List ℕ} (hv : v ∈ t.vertices) :
    branchCount t v = branchingOff t v := by
  classical
  let p : ∀ l : Fin v.length, Fin (t.degreeAt (v.take l)) := fun l =>
    ⟨v.getD l 0, path_lt_degree t hv l⟩
  let ι : Type := Σ l : Fin v.length, {c : Fin (t.degreeAt (v.take l)) // c ≠ p l}
  let F : ι → List ℕ := fun z => v.take z.1 ++ [z.2.1.val]
  let S : Set (List ℕ) := {w ∈ {w | w ∈ t.vertices} | BranchesRight v w ∨ BranchesLeft v w}
  have hcard : (Set.univ : Set ι).ncard = S.ncard := by
    apply Set.ncard_congr (fun z _ => F z)
    · intro z _
      have hc : z.2.1.val < t.degreeAt (v.take z.1) := z.2.1.isLt
      have hne : z.2.1.val ≠ v.getD z.1 0 := by
        intro he
        exact z.2.property (Fin.ext he)
      refine ⟨child_mem_vertices t hv z.1 hc, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨z.1, z.1.isLt, z.2.1.val, rfl, hlt⟩
      · exact Or.inl ⟨z.1, z.1.isLt, z.2.1.val, rfl, hgt⟩
    · intro a b _ _ heq
      have hlen := congrArg List.length heq
      have hab : a.1 = b.1 := by
        apply Fin.ext
        simp only [F, List.length_append, List.length_singleton, List.length_take,
          min_eq_left a.1.isLt.le, min_eq_left b.1.isLt.le] at hlen
        omega
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨b₁, b₂⟩ := b
      dsimp only at hab
      subst b₁
      dsimp only [F] at heq
      have hv := List.singleton_injective (List.append_cancel_left heq)
      have he : a₂ = b₂ := Subtype.ext (Fin.ext hv)
      rw [he]
    · intro w hw
      rcases hw with ⟨hwv, hbr⟩
      have hprefix (l : ℕ) (hl : l < v.length) : t.IsVertex (v.take l) := by
        apply IsVertex.prefix (u := v.take l) (v := v.drop l)
        simpa using (mem_vertices_iff t v).mp hv
      have hside (l : ℕ) (hl : l < v.length) (c : ℕ)
          (hwv : v.take l ++ [c] ∈ t.vertices) : c < t.degreeAt (v.take l) := by
        obtain ⟨s, hs⟩ := hprefix l hl
        have hwc : t.IsVertex (v.take l ++ [c]) := (mem_vertices_iff t _).mp hwv
        have hcc := (isVertex_append_singleton_iff hs c).mp hwc
        simpa only [degreeAt_of_fringe hs] using hcc
      have hmake (l : ℕ) (hl : l < v.length) (c : ℕ)
          (hc : c < t.degreeAt (v.take l)) (hne : c ≠ v.getD l 0) :
          ∃ a, ∃ _ : a ∈ (Set.univ : Set ι), F a = v.take l ++ [c] := by
        exact ⟨⟨⟨l, hl⟩, ⟨⟨c, hc⟩, fun he => hne (congrArg Fin.val he)⟩⟩,
          Set.mem_univ _, rfl⟩
      rcases hbr with ⟨l, hl, c, rfl, hcmp⟩ | ⟨l, hl, c, rfl, hcmp⟩
      · exact hmake l hl c (hside l hl c hwv) (by omega)
      · exact hmake l hl c (hside l hl c hwv) (by omega)
  change S.ncard = branchingOff t v
  rw [← hcard, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc
    (∑ l : Fin v.length, Fintype.card {c : Fin (t.degreeAt (v.take l)) // c ≠ p l}) =
        ∑ l : Fin v.length, (t.degreeAt (v.take l) - 1) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hc := Fintype.card_subtype_compl (fun c : Fin (t.degreeAt (v.take l)) => c = p l)
      simp
    _ = ((List.range v.length).map fun l => t.degreeAt (v.take l) - 1).sum := by
      have hsum (N : ℕ) (f : ℕ → ℕ) :
          (∑ i ∈ Finset.range N, f i) = ((List.range N).map f).sum := by
        induction N with
        | zero => simp
        | succ N ih => simp [Finset.sum_range_succ, List.range_succ, ih]
      exact (Fin.sum_univ_eq_sum_range (fun l => t.degreeAt (v.take l) - 1) v.length).trans
        (hsum v.length fun l => t.degreeAt (v.take l) - 1)

private theorem treeLaw_lintegral_inv_generation (hc : IsCritical μ) (g : ℕ) :
    (∫⁻ T : LocallyFinite.Tree, (generationSize T g : ℝ≥0∞)⁻¹
      ∂Spine.treeLaw μ.toMeasure (offspringMean_ne_zero hc) (offspringMean_ne_top hc)) =
      ENNReal.ofReal (survivalProb μ g) := by
  have hm : offspringMean μ.toMeasure = 1 := (isCritical_iff_offspringMean_eq_one μ).mp hc
  have hs := Spine.lintegral_truncate μ.toMeasure (offspringMean_ne_zero hc)
    (offspringMean_ne_top hc) g (fun t : PlaneTree => (t.generationSize g : ℝ≥0∞)⁻¹)
  rw [hm, one_pow, one_mul] at hs
  calc
    _ = ∫⁻ T : LocallyFinite.Tree, ((truncate g T).generationSize g : ℝ≥0∞)⁻¹
        ∂Spine.treeLaw μ.toMeasure (offspringMean_ne_zero hc) (offspringMean_ne_top hc) := by
      apply lintegral_congr
      intro T
      rw [generationSize_truncate T (le_refl g)]
    _ = ∫⁻ T : LocallyFinite.Tree, (generationSize T g : ℝ≥0∞) *
        ((truncate g T).generationSize g : ℝ≥0∞)⁻¹ ∂bienaymeLaw μ.toMeasure := hs
    _ = ∫⁻ T : LocallyFinite.Tree,
        (survivalEvent g).indicator (fun _ => (1 : ℝ≥0∞)) T ∂bienaymeLaw μ.toMeasure := by
      apply lintegral_congr
      intro T
      rw [generationSize_truncate T (le_refl g)]
      by_cases hz : generationSize T g = 0
      · simp [survivalEvent, hz]
      · rw [Set.indicator_of_mem (by simpa [survivalEvent] using Nat.pos_of_ne_zero hz)]
        exact ENNReal.mul_inv_cancel (by exact_mod_cast hz) (ENNReal.natCast_ne_top _)
    _ = bienaymeLaw μ.toMeasure (survivalEvent g) := by
      change (∫⁻ T : LocallyFinite.Tree,
        (survivalEvent g).indicator 1 T ∂bienaymeLaw μ.toMeasure) = _
      exact lintegral_indicator_one (measurableSet_survivalEvent g)
    _ = ENNReal.ofReal (survivalProb μ g) := by
      rw [survivalProb, ← survivalEvent_eq_compl_extinctBy, measureReal_def]
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

private theorem treeLaw_integral_inv_generation (hc : IsCritical μ) (g : ℕ) :
    (∫ T : LocallyFinite.Tree, 1 / (generationSize T g : ℝ)
      ∂Spine.treeLaw μ.toMeasure (offspringMean_ne_zero hc) (offspringMean_ne_top hc)) =
      survivalProb μ g := by
  let ν := Spine.treeLaw μ.toMeasure (offspringMean_ne_zero hc) (offspringMean_ne_top hc)
  let F : LocallyFinite.Tree → ℝ≥0∞ := fun T => (generationSize T g : ℝ≥0∞)⁻¹
  have hFm : Measurable F :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞)⁻¹)).comp (measurable_generationSize g)
  have hFtop : ∀ᵐ T ∂ν, F T < ∞ := by
    refine ae_lt_top hFm ?_
    rw [show (∫⁻ T, F T ∂ν) = ENNReal.ofReal (survivalProb μ g) from
      treeLaw_lintegral_inv_generation hc g]
    exact ENNReal.ofReal_ne_top
  calc
    _ = ∫ T, (F T).toReal ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with T
      simp [F, one_div]
    _ = (∫⁻ T, F T ∂ν).toReal := integral_toReal hFm.aemeasurable hFtop
    _ = survivalProb μ g := by
      rw [show (∫⁻ T, F T ∂ν) = ENNReal.ofReal (survivalProb μ g) from
        treeLaw_lintegral_inv_generation hc g]
      exact ENNReal.toReal_ofReal measureReal_nonneg

/-- Lemma 22: reciprocal generation size integrates to the survival probability. -/
theorem survivingGeneration_integral_survivalProb (hc : IsCritical μ) (g : ℕ) :
    (∫ T, 1 / (survivingGeneration T g : ℝ) ∂survivingTreeLaw μ hc) = survivalProb μ g := by
  rw [← treeLaw_integral_inv_generation hc g, ← survivingTreeLaw_map_fst hc]
  symm
  exact integral_map measurable_fst.aemeasurable
    ((measurable_of_countable (fun n : ℕ => 1 / (n : ℝ))).comp
      (measurable_generationSize g)).aestronglyMeasurable

/-- Lemma 22 (`lem:sb`), with a constant `C` that the printed bound omits: the probability that
`t_n` is high while every branching count is small. Here `g = u n / (2 B_n)` is an integer, as the
paper assumes. -/
theorem lemma22_proof (h : StableDomain μ α B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ u : ℝ) (n g : ℕ), Admissible μ n → 2 ≤ u → u ≤ B n →
      2 * g * B n = u * n →
      (condTreeLaw μ n).real {t | u * (n / B n) ≤ (t.treeHeight : ℝ) ∧
          ∀ v ∈ t.vertices, (branchCount t v : ℝ) ≤ u ^ (δ - 1) * B n} ≤
        C * (1 / (bgwLaw μ).real {t | t.size = n}) *
          (∫ T, 1 / (survivingGeneration T g : ℝ) ∂survivingTreeLaw μ h.critical) *
          ∫ T in {T | (survivingBranchCount T g : ℝ) ≤ u ^ (δ - 1) * B n},
            1 / sizeScale μ α (survivingBranchCount T g) ∂survivingTreeLaw μ h.critical := by
  obtain ⟨C, hC, hcut⟩ :=
    Scalar.exists_exactSizeHeight_branchingOff_le_inverseNorming_cutting h
  obtain ⟨D, hD, hDcomp⟩ := exists_inv_inverseNorming_le_sizeScale h
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C * D, mul_pos hC0 hD, fun δ u n g hnA hu huB hg => ?_⟩
  have hB0 : 0 < B n := by linarith
  let X := u ^ (δ - 1) * B n
  let m := ⌊X⌋₊
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hm : ∀ k : ℕ, k ≤ m ↔ (k : ℝ) ≤ X := by
    intro k
    exact Nat.le_floor_iff hX0
  have hheight : u * (n / B n) = (2 * g : ℝ) := by
    calc
      u * (n / B n) = u * n / B n := by ring
      _ = (2 * g : ℝ) := (div_eq_iff hB0.ne').mpr hg.symm
  have hsets : {t : PlaneTree | u * (n / B n) ≤ (t.treeHeight : ℝ) ∧
      ∀ v ∈ t.vertices, (branchCount t v : ℝ) ≤ X} =
      {t : PlaneTree | g + g ≤ t.treeHeight ∧
        ∀ v ∈ t.vertices, branchingOff t v ≤ m} := by
    ext t
    constructor
    · rintro ⟨hh, hb⟩
      refine ⟨?_, fun v hv => ?_⟩
      · rw [hheight] at hh
        have hgg : g + g = 2 * g := by omega
        rw [hgg]
        exact_mod_cast hh
      · rw [← branchCount_eq_branchingOff t hv]
        exact (hm _).mpr (hb v hv)
    · rintro ⟨hh, hb⟩
      refine ⟨?_, fun v hv => ?_⟩
      · have hgg : g + g = 2 * g := by omega
        rw [hgg] at hh
        rw [hheight]
        exact_mod_cast hh
      · rw [branchCount_eq_branchingOff t hv]
        exact (hm _).mp (hb v hv)
  rw [show {t : PlaneTree | u * (n / B n) ≤ (t.treeHeight : ℝ) ∧
    ∀ v ∈ t.vertices, (branchCount t v : ℝ) ≤ u ^ (δ - 1) * B n} =
      {t : PlaneTree | u * (n / B n) ≤ (t.treeHeight : ℝ) ∧
        ∀ v ∈ t.vertices, (branchCount t v : ℝ) ≤ X} from rfl, hsets,
    condTreeLaw_real]
  have hnμ : bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 := (admissible_iff μ n).mp hnA
  have hb := hcut n g g m hnμ
  let ρ := spineBranchingLaw μ h.critical g
  let JI := ∫⁻ k : ℕ, (if k ≤ m then ENNReal.ofReal
    (C / (Scalar.inverseNorming B (k : ℝ) : ℝ)) else 0) ∂ρ
  have hJIle : JI ≤ ENNReal.ofReal C := by
    dsimp only [JI]
    calc
      JI ≤ ∫⁻ _k : ℕ, ENNReal.ofReal C ∂ρ := by
        apply lintegral_mono
        intro k
        dsimp only
        split_ifs
        · apply ENNReal.ofReal_le_ofReal
          have hI : 1 ≤ (Scalar.inverseNorming B (k : ℝ) : ℝ) := by
            exact_mod_cast Scalar.one_le_inverseNorming B (k : ℝ)
          exact div_le_self hC0.le hI
        · simp
      _ = ENNReal.ofReal C := by simp
  have hRtop : (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
      ENNReal.ofReal (survivalProb μ g) * JI ≠ ∞ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hnμ) ENNReal.ofReal_ne_top
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJIle
  have hbR : ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
      (PlaneTree.toLocallyFinite '' {t : PlaneTree | g + g ≤ t.treeHeight ∧
        ∀ v ∈ t.vertices, branchingOff t v ≤ m}) ≤
      ((bienaymeLaw μ.toMeasure).real (sizeEvent n))⁻¹ * survivalProb μ g * JI.toReal := by
    have hb' := ENNReal.toReal_mono hRtop hb
    have hp0 : 0 ≤ survivalProb μ g := measureReal_nonneg
    simp only [ENNReal.toReal_mul] at hb'
    rw [ENNReal.toReal_ofReal hp0] at hb'
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv] using hb'
  let JS := ∫⁻ k : ℕ, (if k ≤ m then ENNReal.ofReal (1 / sizeScale μ α k) else 0) ∂ρ
  have hJSle : JS ≤ 1 := by
    dsimp only [JS]
    calc
      JS ≤ ∫⁻ _k : ℕ, (1 : ℝ≥0∞) ∂ρ := by
        apply lintegral_mono
        intro k
        dsimp only
        split_ifs
        · rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          exact (div_le_one (sizeScale_pos h k)).mpr (one_le_sizeScale h k)
        · simp
      _ = 1 := by simp
  have hJIJS : JI.toReal ≤ C * D * JS.toReal := by
    have hle : JI ≤ ENNReal.ofReal (C * D) * JS := by
      calc
        JI ≤ ∫⁻ k : ℕ, (if k ≤ m then
            ENNReal.ofReal (C * D * (1 / sizeScale μ α k)) else 0) ∂ρ := by
          dsimp only [JI]
          apply lintegral_mono
          intro k
          dsimp only
          split_ifs
          · apply ENNReal.ofReal_le_ofReal
            calc
              C / (Scalar.inverseNorming B (k : ℝ) : ℝ) =
                  C * (1 / (Scalar.inverseNorming B (k : ℝ) : ℝ)) := by ring
              _ ≤ C * (D * (1 / sizeScale μ α k)) :=
                mul_le_mul_of_nonneg_left (hDcomp k) hC0.le
              _ = C * D * (1 / sizeScale μ α k) := by ring
          · simp
        _ = ENNReal.ofReal (C * D) * JS := by
          dsimp only [JS]
          rw [← lintegral_const_mul _ (measurable_of_countable _)]
          apply lintegral_congr
          intro k
          split_ifs
          · exact ENNReal.ofReal_mul (mul_nonneg hC0.le hD.le)
          · simp
    have hle' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hJSle)) hle
    simp only [ENNReal.toReal_mul] at hle'
    rw [ENNReal.toReal_ofReal (mul_pos hC0 hD).le] at hle'
    simpa only [ENNReal.toReal_mul] using hle'
  have hmap : JS.toReal = ∫ T in {T | (survivingBranchCount T g : ℝ) ≤ X},
      1 / sizeScale μ α (survivingBranchCount T g) ∂survivingTreeLaw μ h.critical := by
    let F : ℕ → ℝ≥0∞ := fun k => if k ≤ m then ENNReal.ofReal (1 / sizeScale μ α k) else 0
    have hFm : AEMeasurable F ρ := (measurable_of_countable F).aemeasurable
    have hFtop : ∀ᵐ k : ℕ ∂ρ, F k < ∞ := by
      filter_upwards [] with k
      dsimp only [F]
      split_ifs <;> simp
    calc
      JS.toReal = ∫ k, (F k).toReal ∂ρ := by
        change (∫⁻ k, F k ∂ρ).toReal = _
        exact (integral_toReal hFm hFtop).symm
      _ = ∫ k in {k | k ≤ m}, 1 / sizeScale μ α k ∂ρ := by
        rw [← integral_indicator ((Set.to_countable {k : ℕ | k ≤ m}).measurableSet)]
        apply integral_congr_ae
        filter_upwards [] with k
        by_cases hk : k ≤ m <;> simp [F, hk, (sizeScale_pos h (k : ℝ)).le]
      _ = ∫ T in {T | (survivingBranchCount T g : ℝ) ≤ X},
          1 / sizeScale μ α (survivingBranchCount T g) ∂survivingTreeLaw μ h.critical := by
        dsimp only [ρ]
        rw [← survivingTreeLaw_map_branchCount h.critical g]
        have hpre : (fun T => survivingBranchCount T g) ⁻¹' {k : ℕ | k ≤ m} =
            {T | (survivingBranchCount T g : ℝ) ≤ X} := by
          ext T
          change survivingBranchCount T g ≤ m ↔ _
          exact hm _
        rw [← hpre]
        exact setIntegral_map ((Set.to_countable {k : ℕ | k ≤ m}).measurableSet)
          (measurable_of_countable _).aestronglyMeasurable
          (measurable_survivingBranchCount g).aemeasurable
  have hmassEq : (bgwLaw μ).real {t | t.size = n} =
      (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
    rw [measureReal_def, bgwLaw_size, ← measureReal_def]
  rw [survivingGeneration_integral_survivalProb h.critical g, ← hmap, hmassEq]
  calc
    _ ≤ ((bienaymeLaw μ.toMeasure).real (sizeEvent n))⁻¹ * survivalProb μ g * JI.toReal := hbR
    _ ≤ ((bienaymeLaw μ.toMeasure).real (sizeEvent n))⁻¹ * survivalProb μ g *
        (C * D * JS.toReal) := by
      apply mul_le_mul_of_nonneg_left hJIJS
      exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) measureReal_nonneg
    _ = C * D * (1 / (bienaymeLaw μ.toMeasure).real (sizeEvent n)) * survivalProb μ g *
        JS.toReal := by ring

end StableBGWTailBounds
