/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
public import BGW.StableTrees.Scalar.WalkVector
public import BGW.LocallyFinite.ExcursionLaw
public import BGW.Tree.ForestCycle
public import BGW.LocallyFinite.ForestWalkLaw
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Topology.Instances.ENat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Transfer between the two encodings of the walk

Links the law `stepsLaw` of an infinite sequence of steps with the finite walks and the aperiodicity
condition used in the library `BGW`.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees
open scoped ENNReal BigOperators

namespace StableBGWTailBounds

/-- The first `n` offspring counts have the finite product law. -/
theorem stepsLaw_map_counts (μ : PMF ℕ) (n : ℕ) :
    (stepsLaw μ).map (fun ω (i : Fin n) => ω i) = Measure.pi fun _ : Fin n => μ.toMeasure := by
  let e : Fin n ≃ {x // x ∈ Finset.range n} :=
    { toFun := fun i => ⟨i, Finset.mem_range.mpr i.isLt⟩
      invFun := fun i => ⟨i, Finset.mem_range.mp i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℕ) e.symm
  calc
    (stepsLaw μ).map (fun ω (i : Fin n) => ω i) =
        ((stepsLaw μ).map (Finset.range n).restrict).map E := by
      symm
      calc
        _ = (stepsLaw μ).map (E ∘ (Finset.range n).restrict) :=
          Measure.map_map E.measurable (by fun_prop)
        _ = _ := by rfl
    _ = (Measure.pi fun _ : {x // x ∈ Finset.range n} => μ.toMeasure).map E := by
      rw [stepsLaw, Measure.infinitePi_map_restrict]
    _ = Measure.pi fun _ : Fin n => μ.toMeasure :=
      Measure.pi_map_piCongrLeft e.symm (fun _ : Fin n => μ.toMeasure)

/-- The finite increment projection is measurable. -/
theorem measurable_steps (n : ℕ) : Measurable (steps n) := by
  unfold steps step
  fun_prop

/-- The finite increment vector has the library's product walk law. -/
theorem stepsLaw_map_steps (μ : PMF ℕ) (n : ℕ) :
    (stepsLaw μ).map (steps n) = Scalar.walkVecLaw μ n := by
  calc
    (stepsLaw μ).map (steps n) = (stepsLaw μ).map
        ((fun ω (i : Fin n) => ((ω i : ℤ) - 1)) ∘ (fun ω (i : Fin n) => ω i)) := rfl
    _ = ((stepsLaw μ).map (fun ω (i : Fin n) => ω i)).map
        (fun ω (i : Fin n) => ((ω i : ℤ) - 1)) :=
      (Measure.map_map (measurable_of_countable _) (by fun_prop)).symm
    _ = Scalar.walkVecLaw μ n := by rw [stepsLaw_map_counts, Scalar.map_offspring_pi]

/-- A prefix of the infinite walk is the sum of the same prefix of a finite increment vector. -/
theorem walk_eq_sum_take (ω : ℕ → ℕ) {n k : ℕ} (hk : k ≤ n) :
    walk ω k = ((List.ofFn (steps n ω)).take k).sum := by
  rw [← Fin.ofFn_take_eq_take_ofFn hk (steps n ω), List.sum_ofFn]
  simp only [Fin.take_apply, steps, Fin.val_castLE]
  rw [Fin.sum_univ_eq_sum_range]
  rfl

/-- The extended-natural hitting time equals `n` exactly when the endpoint is `-j` and no strictly
earlier prefix has that value. -/
theorem hittingTime_eq_iff {j n : ℕ} (ω : ℕ → ℕ) :
    hittingTime j ω = n ↔ walk ω n = -(j : ℤ) ∧ ∀ m < n, walk ω m ≠ -(j : ℤ) := by
  simp only [hittingTime, ENat.iInf_eq_natCast_iff]
  constructor
  · rintro ⟨⟨k, hk⟩, hmin⟩
    have hw : walk ω k = -(j : ℤ) := by
      by_contra h
      simp [h] at hk
    have hkn : k = n := (by simpa [hw] using hk : k = n ∧ n ≤ k).1
    subst k
    refine ⟨hw, fun m hm => ?_⟩
    intro hwm
    have := hmin m
    simp [hwm] at this
    omega
  · rintro ⟨hn, hbefore⟩
    constructor
    · exact ⟨n, by simp [hn]⟩
    · intro k
      by_cases hk : walk ω k = -(j : ℤ)
      · have hnk : ¬ k < n := fun h => hbefore k h hk
        simp [hk]
        omega
      · simp [hk]

/-- The event `hittingTime j = n` is exactly the library's forest-code event on the first `n`
increments. -/
theorem hittingTime_eq_forestCode_iff {j n : ℕ} (ω : ℕ → ℕ) :
    hittingTime j ω = n ↔ IsForestCode j (List.ofFn (steps n ω)) := by
  rw [hittingTime_eq_iff]
  have hsum (k : ℕ) (hk : k ≤ n) : ((List.ofFn (steps n ω)).take k).sum = walk ω k :=
    (walk_eq_sum_take ω hk).symm
  have htotal : (List.ofFn (steps n ω)).sum = walk ω n := by
    have h := hsum n le_rfl
    rw [List.take_of_length_le (by simp)] at h
    exact h
  by_cases hj : j = 0
  · subst j
    constructor
    · rintro ⟨hend, hbefore⟩
      have hn0 : n = 0 := by
        by_contra hn
        exact hbefore 0 (Nat.pos_of_ne_zero hn) (by simp [walk])
      subst n
      simp [IsForestCode, walk] at hend ⊢
    · rintro ⟨-, hend, hbefore⟩
      have hn0 : n = 0 := by
        by_contra hn
        have := hbefore 0 (by simp [List.length_ofFn, Nat.pos_of_ne_zero hn])
        simp at this
      subst n
      simp [walk] at hend ⊢
  · have hjpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    constructor
    · rintro ⟨hend, hbefore⟩
      have hgt (m : ℕ) (hm : m < n) : -(j : ℤ) < walk ω m := by
        induction m with
        | zero => simp [walk]; exact_mod_cast hjpos
        | succ m ih =>
          have hm' : m < n := by omega
          have hprev := ih hm'
          have hstep : -1 ≤ step ω m := by simp only [step]; omega
          have hsucc : walk ω (m + 1) = walk ω m + step ω m := by
            simp [walk, Finset.sum_range_succ]
          have hge : -(j : ℤ) ≤ walk ω (m + 1) := by rw [hsucc]; omega
          exact lt_of_le_of_ne hge (Ne.symm (hbefore (m + 1) hm))
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        simp only [steps, step]
        omega
      · exact htotal.trans hend
      · intro i hi
        rw [hsum i (Nat.le_of_lt (by simpa only [List.length_ofFn] using hi))]
        exact hgt i (by simpa only [List.length_ofFn] using hi)
    · rintro ⟨-, hend, hbefore⟩
      refine ⟨?_, ?_⟩
      · exact htotal.symm.trans hend
      · intro m hm heq
        have hmn : m < (List.ofFn (steps n ω)).length := by simpa using hm
        have := hbefore m hmn
        rw [hsum m (Nat.le_of_lt hm), heq] at this
        exact (lt_irrefl _ this)

/-- Count vectors whose increment word is a forest code hitting `-j` for the first time at its
terminal position. -/
def countForestCodes (j n : ℕ) : Set (Fin n → ℕ) := {ω | IsForestCode j (stepWord ω)}

/-- Membership in `countForestCodes` is the forest-code predicate on the step word. -/
theorem mem_countForestCodes {j n : ℕ} (v : Fin n → ℕ) :
    v ∈ countForestCodes j n ↔ IsForestCode j (stepWord v) := Iff.rfl

/-- A forest code with one component is precisely a tree excursion. -/
theorem countForestCodes_one (n : ℕ) : countForestCodes 1 n = countExcursions n := by
  ext ω
  change IsForestCode 1 (stepWord ω) ↔ IsTreeExcursion (stepWord ω)
  constructor
  · rintro ⟨hge, hsum, hpre⟩
    refine ⟨hge, by simpa using hsum, fun i hi => ?_⟩
    have := hpre i hi
    omega
  · rintro ⟨hge, hsum, hpre⟩
    refine ⟨hge, by simpa using hsum, fun i hi => ?_⟩
    have := hpre i hi
    omega

/-- Conditioning and pushing forward commute when the conditioning event is the preimage of the
target event. -/
theorem map_cond_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (f : X → Y) (hf : Measurable f) (A : Set Y) (hA : MeasurableSet A) :
    (ν[|f ⁻¹' A]).map f = (ν.map f)[|A] := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hf.aemeasurable,
    Measure.restrict_map hf hA, Measure.map_apply hf hA]

/-- The hitting-time event on the infinite sequence is the pullback of `countForestCodes`. -/
theorem hittingTime_event_eq_preimage (j n : ℕ) :
    {ω | hittingTime j ω = n} =
      (fun ω (i : Fin n) => ω i) ⁻¹' countForestCodes j n := by
  ext ω
  exact hittingTime_eq_forestCode_iff ω

/-- The endpoint event on the infinite sequence is the pullback of `countForestBridges`. -/
theorem walk_endpoint_event_eq_preimage (j n : ℕ) :
    {ω | walk ω n = -(j : ℤ)} =
      (fun ω (i : Fin n) => ω i) ⁻¹' countForestBridges j n := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, countForestBridges]
  have hsum : walk ω n = ((∑ i ∈ Finset.range n, ω i : ℕ) : ℤ) - n := by
    simp [walk, step, Finset.sum_sub_distrib]
  rw [hsum, Fin.sum_univ_eq_sum_range]
  omega

/-- The mass of a finite hitting-time event is its finite-product mass. -/
theorem stepsLaw_hittingTime_mass (μ : PMF ℕ) (j n : ℕ) :
    stepsLaw μ {ω | hittingTime j ω = n} =
      (Measure.pi fun _ : Fin n => μ.toMeasure) (countForestCodes j n) := by
  rw [hittingTime_event_eq_preimage, ← Measure.map_apply (by fun_prop)
    (Set.to_countable _).measurableSet, stepsLaw_map_counts]

/-- The first-passage mass for one tree is the mass of the exact-size tree event. -/
theorem stepsLaw_hittingTime_one_mass (μ : PMF ℕ) (n : ℕ) :
    stepsLaw μ {ω | hittingTime 1 ω = n} =
      LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent n) := by
  rw [stepsLaw_hittingTime_mass, countForestCodes_one, pi_countExcursions]

/-- The mass of a finite endpoint event is its finite-product mass. -/
theorem stepsLaw_walk_endpoint_mass (μ : PMF ℕ) (j n : ℕ) :
    stepsLaw μ {ω | walk ω n = -(j : ℤ)} =
      (Measure.pi fun _ : Fin n => μ.toMeasure) (countForestBridges j n) := by
  rw [walk_endpoint_event_eq_preimage, ← Measure.map_apply (by fun_prop)
    (Set.to_countable _).measurableSet, stepsLaw_map_counts]

/-- The finite offspring counts under the hitting-time conditional law have the conditioned product
law on `countForestCodes`. -/
theorem cond_stepsLaw_hittingTime_map_counts (μ : PMF ℕ) (j n : ℕ) :
    ((stepsLaw μ)[|{ω | hittingTime j ω = n}]).map (fun ω (i : Fin n) => ω i) =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countForestCodes j n] := by
  rw [hittingTime_event_eq_preimage, map_cond_preimage _ _ (by fun_prop) _
    (Set.to_countable _).measurableSet, stepsLaw_map_counts]

/-- The finite offspring counts under the endpoint conditional law have the conditioned product law
on `countForestBridges`. -/
theorem cond_stepsLaw_walk_endpoint_map_counts (μ : PMF ℕ) (j n : ℕ) :
    ((stepsLaw μ)[|{ω | walk ω n = -(j : ℤ)}]).map (fun ω (i : Fin n) => ω i) =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countForestBridges j n] := by
  rw [walk_endpoint_event_eq_preimage, map_cond_preimage _ _ (by fun_prop) _
    (Set.to_countable _).measurableSet, stepsLaw_map_counts]

/-- Hitting times are measurable functions on the infinite product space. -/
theorem measurable_hittingTime (j : ℕ) : Measurable (hittingTime j) := by
  rw [ENat.measurable_iff]
  intro n
  have hwalk (k : ℕ) : Measurable (fun ω => walk ω k) := by
    unfold walk step
    fun_prop
  have heq : hittingTime j ⁻¹' ({(n : ℕ∞)} : Set ℕ∞) =
      {ω | walk ω n = -(j : ℤ)} ∩ ⋂ m : Fin n, {ω | walk ω m ≠ -(j : ℤ)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter]
    rw [hittingTime_eq_iff]
    constructor
    · rintro ⟨hend, hbefore⟩
      exact ⟨hend, fun m => hbefore m m.isLt⟩
    · rintro ⟨hend, hbefore⟩
      exact ⟨hend, fun m hm => hbefore ⟨m, hm⟩⟩
  rw [heq]
  exact (hwalk n (MeasurableSet.singleton _)).inter
    (.iInter fun m => (hwalk m (MeasurableSet.singleton _)).compl)

end StableBGWTailBounds
