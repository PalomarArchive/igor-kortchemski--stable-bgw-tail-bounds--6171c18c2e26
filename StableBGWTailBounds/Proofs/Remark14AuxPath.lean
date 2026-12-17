/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.BridgeDefs
public import StableBGWTailBounds.Proofs.Theorem12AuxPath
import BGW.StableTrees.StableBridgeMinimum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Path identities for Remark 14

The first value-minimum time agrees with the Vervaat time almost surely. Cyclic time addition
preserves the uniform law, and the random-shift and reversal identities identify the law of the
excursion at a uniform time with the law of the bridge supremum.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set BGW BGW.StableTrees BGW.StableTrees.Scalar
open BGW.Skorokhod
open scoped Topology ENNReal unitInterval

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

namespace Remark14

/-- At a unique continuous generalized minimum, the first value minimizer is the Vervaat time. -/
theorem argminTime_eq_vervaatTime (f : D 1 ℝ)
    (hc : ContinuousAt f (vervaatTime f))
    (hu : ∀ s : I, IsGenMinimizer f s → s = vervaatTime f) :
    argminTime f = vervaatTime f := by
  have hl := hc.continuousWithinAt (s := Iic (vervaatTime f)) |>.leftLim_eq
  have hv : f (vervaatTime f) = ⨅ s, f s := by
    simpa only [hl, min_self] using min_leftLim_vervaatTime f
  have hset : {t : ℝ | ∃ h : t ∈ I, f ⟨t, h⟩ = ⨅ s, f s} =
      {(vervaatTime f : ℝ)} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht, hmin⟩
      have hg : IsGenMinimizer f ⟨t, ht⟩ := by
        apply le_antisymm
        · exact (min_le_right _ _).trans_eq hmin
        · exact iInf_le_genVal f _
      exact congrArg Subtype.val (hu _ hg)
    · rintro rfl
      exact ⟨(vervaatTime f).property, hv⟩
  unfold argminTime
  change Set.projIcc 0 1 zero_le_one
    (sInf {t : ℝ | ∃ h : t ∈ I, f ⟨t, h⟩ = ⨅ s, f s}) = _
  rw [hset, csInf_singleton]
  exact Set.projIcc_of_mem zero_le_one (vervaatTime f).property

/-- The two first-minimum times agree almost surely under the stable bridge law. -/
theorem ae_argminTime_eq_vervaatTime {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableBridgeLaw θ : Measure (D 1 ℝ)),
      argminTime f = vervaatTime f := by
  filter_upwards [stableBridgeLaw_ae_minimum hθ] with f hf
  exact argminTime_eq_vervaatTime f hf.2.2.1 hf.2.2.2

end Remark14

namespace Remark14

/-- The circle representative of a time in `[0,1]`. -/
private def circleTime (t : I) : UnitAddCircle := ((t : ℝ) : UnitAddCircle)

/-- The representative in `(0,1]` of a point of the unit circle. -/
private noncomputable def timeRep (x : UnitAddCircle) : I :=
  let r := AddCircle.equivIoc (1 : ℝ) 0 x
  ⟨r, r.property.1.le, by simpa only [zero_add] using r.property.2⟩

private theorem circleTime_timeRep (x : UnitAddCircle) : circleTime (timeRep x) = x :=
  AddCircle.coe_equivIoc

private theorem measurePreserving_timeRep :
    MeasurePreserving timeRep (volume : Measure UnitAddCircle) (volume : Measure I) := by
  let S := Ioc (0 : ℝ) (0 + 1)
  let r := AddCircle.measurableEquivIoc (1 : ℝ) 0
  have hr : MeasurePreserving r volume (volume.comap (Subtype.val : S → ℝ)) :=
    AddCircle.measurePreserving_equivIoc 1
  have hm : Measurable timeRep := by
    unfold timeRep
    have he : Measurable (fun x : UnitAddCircle => (r x : ℝ)) :=
      measurable_subtype_coe.comp hr.measurable
    exact he.subtype_mk
  refine ⟨hm, ?_⟩
  apply (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective
  rw [unitInterval.measurePreserving_coe.map_eq, Measure.map_map measurable_subtype_coe hm]
  have hc := (measurePreserving_subtype_coe (s := S) measurableSet_Ioc).comp hr
  change volume.map (Subtype.val ∘ r) = _
  rw [hc.map_eq]
  change volume.restrict (Ioc (0 : ℝ) (0 + 1)) = _
  rw [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private theorem measurable_circleTime : Measurable circleTime :=
  AddCircle.measurable_mk'.comp measurable_subtype_coe

private theorem measurePreserving_circleTime :
    MeasurePreserving circleTime (volume : Measure I) (volume : Measure UnitAddCircle) := by
  refine ⟨measurable_circleTime, ?_⟩
  rw [← measurePreserving_timeRep.map_eq]
  rw [Measure.map_map measurable_circleTime measurePreserving_timeRep.measurable]
  have h : circleTime ∘ timeRep = id := funext circleTime_timeRep
  rw [h, Measure.map_id]

/-- Joint addition modulo one is measurable. -/
theorem measurable_addMod_uncurry : Measurable (fun p : I × I => addMod p.1 p.2) := by
  have hadd : Measurable (fun p : I × I => (p.1 : ℝ) + p.2) :=
    (measurable_subtype_coe.comp measurable_fst).add (measurable_subtype_coe.comp measurable_snd)
  apply continuous_projIcc.measurable.comp
  exact Measurable.ite (measurableSet_le hadd measurable_const) hadd (hadd.sub_const 1)

/-- Addition modulo one by a fixed time is measurable. -/
theorem measurable_addMod (s : I) : Measurable (addMod s) :=
  measurable_addMod_uncurry.comp (measurable_const.prodMk measurable_id)

private theorem addMod_eq_timeRep (s u : I) (h : (s : ℝ) + u ≠ 0) :
    addMod s u = timeRep (circleTime s + circleTime u) := by
  apply Subtype.ext
  let x : ℝ := if (s : ℝ) + u ≤ 1 then (s : ℝ) + u else (s : ℝ) + u - 1
  have hx : x ∈ Ioc (0 : ℝ) (0 + 1) := by
    have hs0 : 0 < (s : ℝ) + u := lt_of_le_of_ne
      (add_nonneg s.2.1 u.2.1) (Ne.symm h)
    constructor
    · dsimp [x]
      split_ifs <;> linarith [s.2.2, u.2.2]
    · dsimp [x]
      split_ifs with hsum
      · simpa only [zero_add] using hsum
      · linarith [s.2.2, u.2.2]
  have hx' : x ∈ I := by
    change 0 ≤ x ∧ x ≤ 1
    simpa only [zero_add] using And.intro hx.1.le hx.2
  have hadd : addMod s u = ⟨x, hx'⟩ := by
    apply Subtype.ext
    unfold addMod
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx')
  rw [hadd]
  change x = (AddCircle.equivIoc (1 : ℝ) 0 (circleTime s + circleTime u) : ℝ)
  rw [show circleTime s + circleTime u = (((s : ℝ) + u : ℝ) : UnitAddCircle) by
    simp only [circleTime, AddCircle.coe_add]]
  rw [show (((s : ℝ) + u : ℝ) : UnitAddCircle) = (x : UnitAddCircle) by
    dsimp [x]
    split_ifs with hs
    · rfl
    · rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      rfl]
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hx).symm

/-- Addition modulo one preserves the uniform law on `[0,1]`. -/
theorem measurePreserving_addMod (s : I) : MeasurePreserving (addMod s) volume volume := by
  have hmp := measurePreserving_timeRep.comp
    ((measurePreserving_add_left volume (circleTime s)).comp measurePreserving_circleTime)
  refine ⟨measurable_addMod s, ?_⟩
  have heq : addMod s =ᵐ[volume]
      (timeRep ∘ (fun x => circleTime s + x) ∘ circleTime) := by
    by_cases hs : s = 0
    · subst s
      have h0 : ∀ᵐ u : I ∂volume, u ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [h0] with u hu
      exact addMod_eq_timeRep 0 u (by simpa using hu)
    · filter_upwards [] with u
      apply addMod_eq_timeRep
      have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (fun h => hs (Subtype.ext h.symm))
      linarith [u.2.1]
  exact (Measure.map_congr heq).trans hmp.map_eq

end Remark14

/-- Remark 14 (`rem:rayleigh`): the bridge shifted at a fixed time has the law of the bridge. -/
theorem remark14_shift_proof (hα : 1 < α ∧ α ≤ 2) (s : I) :
    (stableBridgeLaw α : Measure (D 1 ℝ)).map (excursionCyclicShift s) =
      (stableBridgeLaw α : Measure (D 1 ℝ)) :=
  map_excursionCyclicShift_stableBridgeLaw hα s

/-- Remark 14 (`rem:rayleigh`): the bridge shifted at `T^*` has the law of the excursion. -/
theorem remark14_vervaat_proof (hα : 1 < α ∧ α ≤ 2) :
    (stableBridgeLaw α : Measure (D 1 ℝ)).map (fun f => excursionCyclicShift (argminTime f) f) =
      (levyExcLaw α : Measure (D 1 ℝ)) := by
  rw [← VervaatIto.map_vervaatD_stableBridgeLaw hα]
  apply Measure.map_congr
  filter_upwards [Remark14.ae_argminTime_eq_vervaatTime hα,
    stableBridgeLaw_ae_minimum hα] with f htime hf
  have hl := hf.2.2.1.continuousWithinAt (s := Iic (vervaatTime f)) |>.leftLim_eq
  have hv : f (vervaatTime f) = ⨅ s, f s := by
    simpa only [hl, min_self] using min_leftLim_vervaatTime f
  rw [htime, ← vervaatD_eq_excursionCyclicShift hv]

/-- Remark 14 (`rem:rayleigh`): for `U` uniform and independent of the bridge, `[T^* + U]` is
uniform and independent of the bridge. -/
theorem remark14_uniform_proof (hα : 1 < α ∧ α ≤ 2) :
    ((stableBridgeLaw α : Measure (D 1 ℝ)).prod (volume : Measure I)).map
        (fun p => (p.1, addMod (argminTime p.1) p.2)) =
      (stableBridgeLaw α : Measure (D 1 ℝ)).prod (volume : Measure I) := by
  let μ := (stableBridgeLaw α : Measure (D 1 ℝ))
  let ν := (volume : Measure I)
  let T : D 1 ℝ × I → D 1 ℝ × I := fun p => (p.1, addMod (vervaatTime p.1) p.2)
  have hT : Measurable T := measurable_fst.prodMk
    ((Remark14.measurable_addMod_uncurry).comp
      ((measurable_vervaatTime.comp measurable_fst).prodMk measurable_snd))
  have heq : (fun p : D 1 ℝ × I => (p.1, addMod (argminTime p.1) p.2)) =ᵐ[μ.prod ν] T := by
    have h := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
      (Remark14.ae_argminTime_eq_vervaatTime hα)
    filter_upwards [h] with p hp
    simp only [T, hp]
  change (μ.prod ν).map _ = μ.prod ν
  rw [Measure.map_congr heq]
  refine (Measure.prod_eq ?_).symm
  intro A C hA hC
  rw [Measure.map_apply hT (hA.prod hC), Measure.prod_apply (hT (hA.prod hC))]
  have hsection (f : D 1 ℝ) :
      ν (Prod.mk f ⁻¹' (T ⁻¹' (A ×ˢ C))) = A.indicator (fun _ => ν C) f := by
    classical
    by_cases hf : f ∈ A
    · rw [Set.indicator_of_mem hf]
      have hpre : Prod.mk f ⁻¹' (T ⁻¹' (A ×ˢ C)) = addMod (vervaatTime f) ⁻¹' C := by
        ext u
        simp [T, hf]
      rw [hpre, ← Measure.map_apply (Remark14.measurable_addMod _) hC,
        (Remark14.measurePreserving_addMod _).map_eq]
    · rw [Set.indicator_of_notMem hf]
      have hpre : Prod.mk f ⁻¹' (T ⁻¹' (A ×ˢ C)) = ∅ := by
        ext u
        simp [T, hf]
      rw [hpre, measure_empty]
  simp_rw [hsection]
  rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_comm]

namespace Remark14

/-- On a pinned path, cyclic shift is evaluation at addition modulo one, centered at the
shift time. -/
theorem excursionCyclicShift_apply_addMod {f : D 1 ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    (s t : I) : excursionCyclicShift s f t = f (addMod s t) - f s := by
  by_cases h : (s : ℝ) + t ≤ 1
  · simp [excursionCyclicShift_apply, addMod, h]
  · simp [excursionCyclicShift_apply, addMod, h, h0, h1]

private theorem addMod_self_symm (s : I) : addMod s (σ s) = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (if (s : ℝ) + (1 - s) ≤ 1 then (s : ℝ) + (1 - s)
    else (s : ℝ) + (1 - s) - 1)) = 1
  simp

/-- A nonnegative pinned excursion has value at `u` equal to minus the infimum of its shift. -/
theorem neg_iInf_excursionCyclicShift {e : D 1 ℝ} (h0 : e 0 = 0) (h1 : e 1 = 0)
    (hnn : ∀ t, 0 ≤ e t) (u : I) :
    -(⨅ t, excursionCyclicShift u e t) = e u := by
  have hval (t : I) : excursionCyclicShift u e t = e (addMod u t) - e u :=
    excursionCyclicShift_apply_addMod h0 h1 u t
  have hinf : (⨅ t, excursionCyclicShift u e t) = -(e u) := by
    apply le_antisymm
    · calc
        (⨅ t, excursionCyclicShift u e t) ≤ excursionCyclicShift u e (σ u) :=
          ciInf_le (isBounded_range _).bddBelow _
        _ = -(e u) := by rw [hval, addMod_self_symm, h1]; ring
    · apply le_ciInf
      intro t
      rw [hval]
      linarith [hnn (addMod u t)]
  rw [hinf, neg_neg]

end Remark14

/-- Remark 14 (`rem:rayleigh`): the excursion at an independent uniform time has the law of the
supremum of the bridge. -/
theorem remark14_uniformPoint_proof (hα : 1 < α ∧ α ≤ 2) :
    ((levyExcLaw α : Measure (D 1 ℝ)).prod (volume : Measure I)).map (fun p => p.1 p.2) =
      (stableBridgeLaw α : Measure (D 1 ℝ)).map (fun f => ⨆ s, f s) := by
  let P := (levyExcLaw α : Measure (D 1 ℝ)).prod (volume : Measure I)
  let μ := (stableBridgeLaw α : Measure (D 1 ℝ))
  let S : D 1 ℝ × I → D 1 ℝ := fun p => excursionCyclicShift p.2 p.1
  have hS : Measurable S := measurable_excursionCyclicShift_uncurry
  have hi : Measurable (fun f : D 1 ℝ => -(⨅ s, f s)) :=
    (lipschitzWith_one_iInf zero_le_one).continuous.measurable.neg
  have hs : Measurable (fun f : D 1 ℝ => ⨆ s, f s) :=
    (lipschitzWith_one_iSup zero_le_one).continuous.measurable
  have heval : (fun p : D 1 ℝ × I => p.1 p.2) =ᵐ[P] fun p => -(⨅ s, S p s) := by
    have he := (Measure.quasiMeasurePreserving_fst
      (μ := (levyExcLaw α : Measure (D 1 ℝ))) (ν := (volume : Measure I))).ae
      (levyExcLaw_endpoints_pos hα)
    filter_upwards [he] with p hp
    have hnn : ∀ t, 0 ≤ p.1 t := fun t => by
      rcases lt_trichotomy (t : ℝ) 0 with ht | ht | ht
      · have : t = 0 := Subtype.ext (le_antisymm ht.le t.2.1)
        subst t
        exact hp.1.ge
      · have ht' : t = 0 := Subtype.ext ht
        subst t
        exact hp.1.ge
      · by_cases ht1 : (t : ℝ) = 1
        · have : t = 1 := Subtype.ext ht1
          subst t
          exact hp.2.2.1.ge
        · exact (hp.2.1 t ht (lt_of_le_of_ne t.2.2 ht1)).le
    exact (Remark14.neg_iInf_excursionCyclicShift hp.1 hp.2.2.1 hnn p.2).symm
  have hrev : (fun f : D 1 ℝ => -(⨅ s, f s)) =ᵐ[μ] fun f => ⨆ s, reverseBridge f s := by
    filter_upwards [stableBridgeLaw_ae_existsUnique_continuous_minimizer hα] with f hf
    obtain ⟨_, g, _, _, hc, hg, _⟩ := hf
    exact (iSup_reverseBridge_of_continuous_minimum f g hc hg).symm
  change P.map _ = μ.map _
  calc
    P.map (fun p => p.1 p.2) = P.map (fun p => -(⨅ s, S p s)) := Measure.map_congr heval
    _ = (P.map S).map (fun f => -(⨅ s, f s)) := (Measure.map_map hi hS).symm
    _ = μ.map (fun f => -(⨅ s, f s)) := by
      rw [show P.map S = μ from map_excursionCyclicShift_levyExcLaw_prod hα]
    _ = μ.map (fun f => ⨆ s, reverseBridge f s) := Measure.map_congr hrev
    _ = (μ.map reverseBridge).map (fun f => ⨆ s, f s) := (Measure.map_map hs measurable_reverseBridge).symm
    _ = μ.map (fun f => ⨆ s, f s) := by rw [map_reverseBridge_stableBridgeLaw hα]

namespace Remark14

private theorem exists_addMod_value {f : D 1 ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    (s r : I) : ∃ t : I, f (addMod s t) = f r := by
  by_cases hr : r = 0
  · subst r
    exact ⟨σ s, by rw [addMod_self_symm, h1, h0]⟩
  have hr0 : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (fun h => hr (Subtype.ext h.symm))
  by_cases hsr : (s : ℝ) ≤ r
  · let t : I := ⟨(r : ℝ) - s, sub_nonneg.mpr hsr, by linarith [r.2.2, s.2.1]⟩
    refine ⟨t, ?_⟩
    have ht : addMod s t = r := by
      apply Subtype.ext
      unfold addMod
      dsimp [t]
      change ((Set.projIcc 0 1 zero_le_one
        (if (s : ℝ) + ((r : ℝ) - s) ≤ 1 then (s : ℝ) + ((r : ℝ) - s)
          else (s : ℝ) + ((r : ℝ) - s) - 1) : I) : ℝ) = (r : ℝ)
      rw [show (s : ℝ) + ((r : ℝ) - s) = r by ring, ite_eq_left r.2.2]
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one r.property)
    rw [ht]
  · let t : I := ⟨(r : ℝ) + 1 - s, by linarith [s.2.2, r.2.1], by linarith⟩
    refine ⟨t, ?_⟩
    have ht : addMod s t = r := by
      apply Subtype.ext
      unfold addMod
      dsimp [t]
      change ((Set.projIcc 0 1 zero_le_one
        (if (s : ℝ) + ((r : ℝ) + 1 - s) ≤ 1 then (s : ℝ) + ((r : ℝ) + 1 - s)
          else (s : ℝ) + ((r : ℝ) + 1 - s) - 1) : I) : ℝ) = (r : ℝ)
      rw [show (s : ℝ) + ((r : ℝ) + 1 - s) = r + 1 by ring,
        ite_eq_right (by linarith : ¬(r : ℝ) + 1 ≤ 1)]
      rw [add_sub_cancel_right]
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one r.property)
    rw [ht]

/-- Shifting a pinned path at a minimizer does not decrease its supremum. -/
theorem iSup_le_iSup_excursionCyclicShift {f : D 1 ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    {s : I} (hs : f s = ⨅ t, f t) :
    (⨆ t, f t) ≤ ⨆ t, excursionCyclicShift s f t := by
  have hinf : (⨅ t, f t) ≤ 0 := (ciInf_le (isBounded_range f).bddBelow 0).trans_eq h0
  have hfs : f s ≤ 0 := hs.trans_le hinf
  apply ciSup_le
  intro r
  obtain ⟨t, ht⟩ := exists_addMod_value h0 h1 s r
  calc
    f r = (f r - f s) + f s := by ring
    _ = excursionCyclicShift s f t + f s := by
      rw [excursionCyclicShift_apply_addMod h0 h1, ht]
    _ ≤ (⨆ t, excursionCyclicShift s f t) + f s :=
      add_le_add (le_ciSup (isBounded_range _).bddAbove t) (le_refl (f s))
    _ ≤ ⨆ t, excursionCyclicShift s f t := by
      simpa only [add_le_iff_nonpos_right] using hfs

end Remark14

/-- Remark 14 (`rem:rayleigh`): the supremum of the bridge is stochastically smaller than the
supremum of the excursion. -/
theorem remark14_le_proof (hα : 1 < α ∧ α ≤ 2) {u : ℝ} (hu : 0 ≤ u) :
    bridgeSupTail α u ≤ (levyExcLaw α : Measure (D 1 ℝ)).real {f | u ≤ ⨆ s, f s} := by
  have _hu : 0 ≤ u := hu
  let μ := (stableBridgeLaw α : Measure (D 1 ℝ))
  let F : D 1 ℝ → D 1 ℝ := fun f => excursionCyclicShift (argminTime f) f
  have hFm : AEMeasurable F μ := by
    apply (measurable_excursionCyclicShift_uncurry.comp
      (measurable_id.prodMk measurable_vervaatTime)).aemeasurable.congr
    filter_upwards [Remark14.ae_argminTime_eq_vervaatTime hα] with f hf
    exact congrArg (fun s => excursionCyclicShift s f) hf.symm
  have hm : MeasurableSet {f : D 1 ℝ | u ≤ ⨆ s, f s} :=
    measurableSet_le measurable_const (lipschitzWith_one_iSup zero_le_one).continuous.measurable
  unfold bridgeSupTail
  rw [← remark14_vervaat_proof hα, map_measureReal_apply_of_aemeasurable hFm hm]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [stableBridgeLaw_endpoints hα, stableBridgeLaw_ae_minimum hα,
    Remark14.ae_argminTime_eq_vervaatTime hα] with f he hf ht
  intro h
  have hl := hf.2.2.1.continuousWithinAt (s := Iic (vervaatTime f)) |>.leftLim_eq
  have hv : f (vervaatTime f) = ⨅ s, f s := by
    simpa only [hl, min_self] using min_leftLim_vervaatTime f
  have hs : f (argminTime f) = ⨅ s, f s := by rw [ht, hv]
  exact h.trans (Remark14.iSup_le_iSup_excursionCyclicShift he.1 he.2.1 hs)

end StableBGWTailBounds
