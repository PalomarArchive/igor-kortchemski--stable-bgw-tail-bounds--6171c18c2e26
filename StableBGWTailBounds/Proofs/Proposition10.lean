/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.WalkTransfer
import BGW.StableTrees.DiscreteBridgeBasic

/-!
# Proof of Proposition 10

The Vervaat transform of the steps conditioned on `W_n = -1` has the law of the steps conditioned
on `ζ_1 = n`.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite BGW.Skorokhod

namespace StableBGWTailBounds

private theorem firstMinTime_eq_vervaatIndex {n : ℕ} (x : Fin n → ℤ) :
    firstMinTime x = vervaatIndex (List.ofFn x) := by
  unfold firstMinTime vervaatIndex
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, List.length_ofFn, List.sum_take_ofFn]
  rfl

private theorem ofFn_cyclicShift {n : ℕ} (x : Fin n → ℤ) (i : ℕ) :
    List.ofFn (cyclicShift i x) = (List.ofFn x).rotate i := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    simp only [List.getElem_ofFn, cyclicShift, List.getElem_rotate, List.length_ofFn]
    congr 2
    exact congrArg (· % n) (Nat.add_comm i k)

private theorem stepWord_rotateVec {n : ℕ} (v : Fin n → ℕ) :
    stepWord (DiscreteBridge.rotateVec v) =
      (stepWord v).rotate (vervaatIndex (stepWord v)) := by
  unfold DiscreteBridge.rotateVec
  apply stepWord_countsOfWord
  · simp [stepWord]
  · intro a ha
    have hb : a ∈ stepWord v := List.mem_rotate.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    omega

private theorem vervaat_steps_rotateVec {n : ℕ} (v : Fin n → ℕ) :
    vervaat (fun i => (v i : ℤ) - 1) = fun i => (DiscreteBridge.rotateVec v i : ℤ) - 1 := by
  apply List.ofFn_injective
  change List.ofFn (vervaat (fun i => (v i : ℤ) - 1)) = stepWord (DiscreteBridge.rotateVec v)
  rw [stepWord_rotateVec]
  change List.ofFn (cyclicShift (firstMinTime (fun i => (v i : ℤ) - 1))
    (fun i => (v i : ℤ) - 1)) = _
  rw [ofFn_cyclicShift, firstMinTime_eq_vervaatIndex]
  rfl

/-- Proposition 10 (`prop:vervaat`): the Vervaat transform of the steps conditioned on `W_n = -1`
has the law of the steps conditioned on `ζ_1 = n`. -/
theorem proposition10_proof (μ : PMF ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((stepsLaw μ)[|{ω | walk ω n = -1}]).map (fun ω => vervaat (steps n ω)) =
      ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).map (steps n) := by
  have _ := hn
  by_cases hadm : bienaymeLaw μ.toMeasure (sizeEvent n) = 0
  · have hbridge : (Measure.pi fun _ : Fin n => μ.toMeasure) (countBridges n) = 0 := by
      by_contra hb
      exact ((pi_countBridges_ne_zero_iff μ.toMeasure n).mp hb).2 hadm
    have hexc : (Measure.pi fun _ : Fin n => μ.toMeasure) (countExcursions n) = 0 := by
      rw [pi_countExcursions, hadm]
    have hB : stepsLaw μ {ω | walk ω n = -(1 : ℤ)} = 0 := by
      have hb : stepsLaw μ {ω | walk ω n = -(1 : ℤ)} =
          (Measure.pi fun _ : Fin n => μ.toMeasure) (countForestBridges 1 n) := by
        simpa only [Nat.cast_one] using stepsLaw_walk_endpoint_mass μ 1 n
      rw [hb, countForestBridges_one, hbridge]
    have hE : stepsLaw μ {ω | hittingTime 1 ω = n} = 0 := by
      rw [stepsLaw_hittingTime_mass, countForestCodes_one, hexc]
    rw [cond_eq_zero_of_meas_eq_zero hB, cond_eq_zero_of_meas_eq_zero hE]
    simp
  · let c : (ℕ → ℕ) → (Fin n → ℕ) := fun ω i => ω i
    let s : (Fin n → ℕ) → (Fin n → ℤ) := fun v i => (v i : ℤ) - 1
    let v := fun x : Fin n → ℤ => vervaat x
    have hc : Measurable (c : (ℕ → ℕ) → (Fin n → ℕ)) := by dsimp [c]; fun_prop
    have hs : Measurable (s : (Fin n → ℕ) → (Fin n → ℤ)) := measurable_of_countable _
    have hv : Measurable (v : (Fin n → ℤ) → (Fin n → ℤ)) := measurable_of_countable _
    calc
      ((stepsLaw μ)[|{ω | walk ω n = -1}]).map (fun ω => vervaat (steps n ω)) =
          ((stepsLaw μ)[|{ω | walk ω n = -(1 : ℤ)}]).map ((v ∘ s) ∘ c) := rfl
      _ = (((stepsLaw μ)[|{ω | walk ω n = -(1 : ℤ)}]).map c).map (v ∘ s) :=
        (Measure.map_map (hv.comp hs) hc).symm
      _ = ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]).map (v ∘ s) := by
        dsimp only [c]
        have hcounts :
            ((stepsLaw μ)[|{ω | walk ω n = -(1 : ℤ)}]).map (fun ω (i : Fin n) => ω i) =
              (Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n] := by
          simpa only [Nat.cast_one, countForestBridges_one] using
            cond_stepsLaw_walk_endpoint_map_counts μ 1 n
        rw [hcounts]
      _ = ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]).map (s ∘
          DiscreteBridge.rotateVec) := by
        congr 1
        funext x
        exact vervaat_steps_rotateVec x
      _ = (((Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]).map
          DiscreteBridge.rotateVec).map s := (Measure.map_map hs
        (DiscreteBridge.measurable_rotateVec n)).symm
      _ = ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countExcursions n]).map s := by
        exact congrArg (fun ν => ν.map s) (DiscreteBridge.map_rotateVec_cond_countBridges hadm)
      _ = (((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).map c).map s := by
        dsimp only [c]
        rw [cond_stepsLaw_hittingTime_map_counts, countForestCodes_one]
      _ = ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).map (s ∘ c) :=
        Measure.map_map hs hc
      _ = ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).map (steps n) := rfl

end StableBGWTailBounds
