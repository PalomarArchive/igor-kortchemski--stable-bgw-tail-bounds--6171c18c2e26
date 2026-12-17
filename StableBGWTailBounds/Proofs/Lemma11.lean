/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.WalkTransfer
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Proof of Lemma 11

For a function of the steps invariant under cyclic shifts, the expectation on `{ζ_j = n}` is
`j / n` times the expectation on `{W_n = -j}`, and the conditional laws on the two events agree.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees
open scoped ENNReal BigOperators

namespace StableBGWTailBounds.Lemma11

private def rotateCounts {n : ℕ} (i : ℕ) (v : Fin n → ℕ) : Fin n → ℕ :=
  countsOfWord n ((stepWord v).rotate i)

private theorem rotate_rotate_eq_self {α : Type*} (l : List α) {a b : ℕ}
    (h : (a + b) % l.length = 0) : (l.rotate a).rotate b = l := by
  rw [List.rotate_rotate, ← List.rotate_mod, h, List.rotate_zero]

private theorem mod_complement_add {n i : ℕ} (hi : i < n) : ((n - i) % n + i) % n = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · have h1 : (n - i) % n = n - i := Nat.mod_eq_of_lt (by omega)
    rw [h1, show n - i + i = n by omega, Nat.mod_self]

private theorem rotate_mem_forestBridgeWords {x : List ℤ} {j n : ℕ}
    (hx : x ∈ forestBridgeWords j n) (i : ℕ) : x.rotate i ∈ forestBridgeWords j n := by
  obtain ⟨hlen, hge, hsum⟩ := hx
  exact ⟨by simp [hlen], fun a ha => hge a (List.mem_rotate.mp ha),
    by rw [(List.rotate_perm x i).sum_eq]; exact hsum⟩

private theorem tsum_indicator_const_ncard {S : Set ℕ} (hS : S.Finite) (c : ℝ≥0∞) :
    ∑' i, S.indicator (fun _ => c) i = (S.ncard : ℝ≥0∞) * c := by
  rw [tsum_eq_sum (s := hS.toFinset) (fun i hi =>
      Set.indicator_of_notMem (fun h => hi (hS.mem_toFinset.mpr h)) _),
    Finset.sum_congr rfl (fun i hi => Set.indicator_of_mem (hS.mem_toFinset.mp hi) _),
    Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card S hS]

private theorem natCast_mul_cycle_weightedSum (p : ℕ → ℝ≥0∞) (g : List ℤ → ℝ≥0∞)
    {j n : ℕ} (hj : 1 ≤ j)
    (hrot : ∀ x ∈ forestBridgeWords j n, ∀ i, g (x.rotate i) = g x) :
    (n : ℝ≥0∞) * ∑' x : List ℤ,
        Set.indicator {x | IsForestCode j x ∧ x.length = n}
          (fun x => walkWeight p x * g x) x =
      (j : ℝ≥0∞) * ∑' x : List ℤ,
        Set.indicator (forestBridgeWords j n) (fun x => walkWeight p x * g x) x := by
  let B := forestBridgeWords j n
  let FC : Set (List ℤ) := {x | IsForestCode j x ∧ x.length = n}
  let Q : Set (List ℤ × ℕ) :=
    {q | q.1 ∈ B ∧ q.2 < n ∧ IsForestCode j (q.1.rotate q.2)}
  have ha : ∑' q, Q.indicator (fun q => walkWeight p q.1 * g q.1) q =
      (j : ℝ≥0∞) * ∑' x, B.indicator (fun x => walkWeight p x * g x) x := by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ B
    · have hS : ∀ i, Q.indicator (fun q => walkWeight p q.1 * g q.1) (x, i) =
          {i : ℕ | i < x.length ∧ IsForestCode j (x.rotate i)}.indicator
            (fun _ => walkWeight p x * g x) i := by
        intro i
        by_cases hi : i < x.length ∧ IsForestCode j (x.rotate i)
        · rw [Set.indicator_of_mem (show (x, i) ∈ Q from
              ⟨hx, by rw [← hx.1]; exact hi.1, hi.2⟩),
            Set.indicator_of_mem (show i ∈ {i : ℕ | i < x.length ∧
              IsForestCode j (x.rotate i)} from hi)]
        · rw [Set.indicator_of_notMem (show (x, i) ∉ Q from fun h =>
              hi ⟨by rw [hx.1]; exact h.2.1, h.2.2⟩),
            Set.indicator_of_notMem (show i ∉ {i : ℕ | i < x.length ∧
              IsForestCode j (x.rotate i)} from hi)]
      simp_rw [hS]
      have hfin : {i : ℕ | i < x.length ∧ IsForestCode j (x.rotate i)}.Finite :=
        (Set.finite_Iio x.length).subset fun i hi => hi.1
      rw [tsum_indicator_const_ncard hfin, ncard_rotate_isForestCode hx.2.1 hj hx.2.2,
        Set.indicator_of_mem hx]
    · have hz : ∀ i : ℕ, Q.indicator (fun q => walkWeight p q.1 * g q.1) (x, i) = 0 :=
        fun i => Set.indicator_of_notMem (fun h => hx h.1) _
      simp [hz, Set.indicator_of_notMem hx]
  have hb : ∑' q, Q.indicator (fun q => walkWeight p q.1 * g q.1) q =
      (n : ℝ≥0∞) * ∑' y, FC.indicator (fun y => walkWeight p y * g y) y := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    have hfib : ∀ i : ℕ, ∑' x, Q.indicator
        (fun q => walkWeight p q.1 * g q.1) (x, i) =
        if i < n then ∑' y, FC.indicator (fun y => walkWeight p y * g y) y else 0 := by
      intro i
      by_cases hi : i < n
      · rw [ite_eq_left hi]
        have hgi : Function.Injective (fun y : List ℤ => y.rotate ((n - i) % n)) :=
          List.rotate_injective _
        have hrange : Function.support (fun x =>
            Q.indicator (fun q => walkWeight p q.1 * g q.1) (x, i)) ⊆
            Set.range (fun y : List ℤ => y.rotate ((n - i) % n)) := by
          intro x hx
          by_contra hr
          apply hx
          refine Set.indicator_of_notMem (fun hq => hr ⟨x.rotate i, ?_⟩) _
          have hlen : x.length = n := hq.1.1
          exact rotate_rotate_eq_self x (by rw [hlen, add_comm]; exact mod_complement_add hi)
        rw [← hgi.tsum_eq hrange]
        refine tsum_congr fun y => ?_
        by_cases hy : y ∈ FC
        · have hyB : y ∈ B := ⟨hy.2, hy.1.1, hy.1.2.1⟩
          have hmem : (y.rotate ((n - i) % n), i) ∈ Q := by
            refine ⟨rotate_mem_forestBridgeWords hyB _, hi, ?_⟩
            show IsForestCode j ((y.rotate ((n - i) % n)).rotate i)
            rw [rotate_rotate_eq_self y (by rw [hy.2]; exact mod_complement_add hi)]
            exact hy.1
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
          rw [← walkWeight_rotate p y ((n - i) % n), hrot y hyB ((n - i) % n)]
        · have hmem : (y.rotate ((n - i) % n), i) ∉ Q := by
            rintro ⟨hB', -, hfc⟩
            have hlen : y.length = n := by simpa using hB'.1
            apply hy
            refine ⟨?_, hlen⟩
            have heq := rotate_rotate_eq_self y (a := (n - i) % n) (b := i)
              (by rw [hlen]; exact mod_complement_add hi)
            rw [heq] at hfc
            exact hfc
          simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hy]
      · rw [ite_eq_right hi]
        exact (tsum_congr fun x => Set.indicator_of_notMem (fun h => hi h.2.1) _).trans tsum_zero
    simp_rw [hfib]
    rw [tsum_eq_sum (s := Finset.range n) (fun i hi => by
        rw [ite_eq_right (by simpa using hi)]),
      Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  exact hb.symm.trans ha

private theorem tsum_cycle_words_eq_counts {n : ℕ} (p : ℕ → ℝ≥0∞) (g : List ℤ → ℝ≥0∞)
    (G : (Fin n → ℕ) → ℝ≥0∞) (E : Set (List ℤ)) (C : Set (Fin n → ℕ))
    (hvalue : ∀ v, g (stepWord v) = G v)
    (hEC : ∀ v, stepWord v ∈ E ↔ v ∈ C) (hlen : ∀ x ∈ E, x.length = n)
    (hge : ∀ x ∈ E, ∀ a ∈ x, -1 ≤ a) :
    ∑' x, E.indicator (fun x => walkWeight p x * g x) x =
      ∑' v, C.indicator (fun v => (∏ i, p (v i)) * G v) v := by
  have hstep (x : List ℤ) (hx : x ∈ E) :
      stepWord (countsOfWord n x) = x := stepWord_countsOfWord (hlen x hx) (hge x hx)
  have hrange : Function.support (E.indicator (fun x => walkWeight p x * g x)) ⊆
      Set.range (stepWord (n := n)) := by
    intro x hx
    by_contra hr
    apply hx
    refine Set.indicator_of_notMem (fun hxE => hr ?_) _
    exact ⟨countsOfWord n x, hstep x hxE⟩
  rw [← stepWord_injective.tsum_eq hrange]
  refine tsum_congr fun v => ?_
  by_cases hv : v ∈ C
  · have hvE : stepWord v ∈ E := (hEC v).mpr hv
    simp only [Set.indicator_of_mem hvE, Set.indicator_of_mem hv, walkWeight_stepWord]
    rw [hvalue]
  · have hvE : stepWord v ∉ E := mt (hEC v).mp hv
    simp only [Set.indicator_of_notMem hvE, Set.indicator_of_notMem hv]

private theorem lintegral_restrict_eq_tsum (μ : PMF ℕ) {n : ℕ}
    (C : Set (Fin n → ℕ)) (G : (Fin n → ℕ) → ℝ≥0∞) :
    (∫⁻ v in C, G v ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) =
      ∑' v, C.indicator (fun v => (∏ i, μ (v i)) * G v) v := by
  rw [← lintegral_indicator (Set.to_countable C).measurableSet, lintegral_countable']
  refine tsum_congr fun v => ?_
  rw [Measure.pi_singleton]
  by_cases hv : v ∈ C <;>
    simp [PMF.toMeasure_apply_singleton, hv, mul_comm]

private theorem natCast_mul_lintegral_cycle (μ : PMF ℕ) {j n : ℕ} (hj : 1 ≤ j)
    (G : (Fin n → ℕ) → ℝ≥0∞) (hG : ∀ v i, G (rotateCounts i v) = G v) :
    (n : ℝ≥0∞) * (∫⁻ v in countForestCodes j n, G v ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) =
      (j : ℝ≥0∞) *
        (∫⁻ v in countForestBridges j n, G v ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) := by
  let g : List ℤ → ℝ≥0∞ := fun x => G (countsOfWord n x)
  have hrot : ∀ x ∈ forestBridgeWords j n, ∀ i, g (x.rotate i) = g x := by
    intro x hx i
    have hs : stepWord (countsOfWord n x) = x :=
      stepWord_countsOfWord hx.1 hx.2.1
    have h := hG (countsOfWord n x) i
    change G (countsOfWord n ((stepWord (countsOfWord n x)).rotate i)) =
      G (countsOfWord n x) at h
    rw [hs] at h
    exact h
  have hvalue : ∀ v : Fin n → ℕ, g (stepWord v) = G v := by
    intro v
    simp only [g, countsOfWord_stepWord]
  have hcode :
      (∑' x : List ℤ, Set.indicator {x | IsForestCode j x ∧ x.length = n}
        (fun x => walkWeight (fun d => μ d) x * g x) x) =
      ∑' v : Fin n → ℕ, (countForestCodes j n).indicator
        (fun v => (∏ i, μ (v i)) * G v) v := by
    apply tsum_cycle_words_eq_counts (fun d => μ d) g G
    · exact hvalue
    · intro v
      rw [Set.mem_ofPred_eq, StableBGWTailBounds.mem_countForestCodes]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, by simp [stepWord]⟩
    · intro x hx
      exact hx.2
    · intro x hx
      exact hx.1.1
  have hbridge :
      (∑' x : List ℤ, Set.indicator (forestBridgeWords j n)
        (fun x => walkWeight (fun d => μ d) x * g x) x) =
      ∑' v : Fin n → ℕ, (countForestBridges j n).indicator
        (fun v => (∏ i, μ (v i)) * G v) v := by
    apply tsum_cycle_words_eq_counts (fun d => μ d) g G
    · exact hvalue
    · exact stepWord_mem_forestBridgeWords_iff
    · intro x hx
      exact hx.1
    · intro x hx
      exact hx.2.1
  calc
    (n : ℝ≥0∞) * (∫⁻ v in countForestCodes j n, G v ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) =
        (n : ℝ≥0∞) * ∑' v : Fin n → ℕ, (countForestCodes j n).indicator
          (fun v => (∏ i, μ (v i)) * G v) v := by rw [lintegral_restrict_eq_tsum]
    _ = (j : ℝ≥0∞) * ∑' v : Fin n → ℕ, (countForestBridges j n).indicator
          (fun v => (∏ i, μ (v i)) * G v) v := by
      rw [← hcode, ← hbridge]
      exact natCast_mul_cycle_weightedSum (fun d => μ d) g hj hrot
    _ = (j : ℝ≥0∞) *
        (∫⁻ v in countForestBridges j n, G v ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) := by
      rw [lintegral_restrict_eq_tsum]

private def realSteps {n : ℕ} (v : Fin n → ℕ) : Fin n → ℝ :=
  fun i => (((v i : ℤ) - 1 : ℤ) : ℝ)

private theorem stepWord_rotateCounts {n : ℕ} (v : Fin n → ℕ) (i : ℕ) :
    stepWord (rotateCounts i v) = (stepWord v).rotate i := by
  unfold rotateCounts
  apply stepWord_countsOfWord
  · simp [stepWord]
  · intro a ha
    have hb : a ∈ stepWord v := List.mem_rotate.mp ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    omega

private theorem ofFn_cyclicShift' {n : ℕ} {E : Type*} (x : Fin n → E) (i : ℕ) :
    List.ofFn (cyclicShift i x) = (List.ofFn x).rotate i := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    simp only [List.getElem_ofFn, cyclicShift, List.getElem_rotate, List.length_ofFn]
    congr 2
    exact congrArg (· % n) (Nat.add_comm i k)

private theorem realSteps_rotateCounts {n : ℕ} (v : Fin n → ℕ) (i : ℕ) :
    realSteps (rotateCounts i v) = cyclicShift i (realSteps v) := by
  have hi : (fun k => ((rotateCounts i v k : ℤ) - 1)) =
      cyclicShift i (fun k => ((v k : ℤ) - 1)) := by
    apply List.ofFn_injective
    rw [ofFn_cyclicShift']
    exact stepWord_rotateCounts v i
  funext k
  have hk := congrFun hi k
  exact congrArg (fun z : ℤ => (z : ℝ)) hk

private theorem natCast_mul_lintegral_parts (μ : PMF ℕ) {n j : ℕ} (hj : 1 ≤ j)
    (F : (Fin n → ℝ) → ℝ) (hF : ∀ (x : Fin n → ℝ) (i : ℕ), F (cyclicShift i x) = F x) :
    ((n : ℝ≥0∞) *
        (∫⁻ v in countForestCodes j n, ENNReal.ofReal (F (realSteps v))
          ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) =
      (j : ℝ≥0∞) *
        (∫⁻ v in countForestBridges j n, ENNReal.ofReal (F (realSteps v))
          ∂(Measure.pi fun _ : Fin n => μ.toMeasure))) ∧
    ((n : ℝ≥0∞) *
        (∫⁻ v in countForestCodes j n, ENNReal.ofReal (-F (realSteps v))
          ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) =
      (j : ℝ≥0∞) *
        (∫⁻ v in countForestBridges j n, ENNReal.ofReal (-F (realSteps v))
          ∂(Measure.pi fun _ : Fin n => μ.toMeasure))) := by
  constructor <;> apply natCast_mul_lintegral_cycle μ hj <;> intro v i <;>
    rw [realSteps_rotateCounts, hF]

private theorem enorm_eq_ofReal_add_ofReal_neg (x : ℝ) :
    ‖x‖ₑ = ENNReal.ofReal x + ENNReal.ofReal (-x) := by
  by_cases hx : 0 ≤ x
  · rw [Real.enorm_eq_ofReal hx, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx), add_zero]
  · rw [Real.enorm_eq_ofReal_abs, abs_of_neg (lt_of_not_ge hx),
      ENNReal.ofReal_of_nonpos (le_of_lt (lt_of_not_ge hx)), zero_add]

private theorem lintegral_norm_split (μ : PMF ℕ) {n : ℕ} (C : Set (Fin n → ℕ))
    (G : (Fin n → ℕ) → ℝ) :
    (∫⁻ v in C, ‖G v‖ₑ ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) =
      (∫⁻ v in C, ENNReal.ofReal (G v) ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) +
        (∫⁻ v in C, ENNReal.ofReal (-G v) ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) := by
  rw [← lintegral_add_left (measurable_of_countable _)]
  exact lintegral_congr fun v => enorm_eq_ofReal_add_ofReal_neg (G v)

private theorem top_eq_of_not_lt_top {a : ℝ≥0∞} (h : ¬a < ∞) : a = ∞ :=
  top_unique (not_lt.mp h)

private theorem finite_iff_of_nat_mul_eq (n j : ℕ) (hn : 0 < n) (hj : 0 < j)
    (a b : ℝ≥0∞) (h : (n : ℝ≥0∞) * a = (j : ℝ≥0∞) * b) : a < ∞ ↔ b < ∞ := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hj0 : (j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hj)
  constructor
  · intro ha
    by_contra hb
    have hb' := top_eq_of_not_lt_top hb
    have heq := h
    rw [hb', ENNReal.mul_top hj0] at heq
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ha.ne) heq
  · intro hb
    by_contra ha
    have ha' := top_eq_of_not_lt_top ha
    have heq := h
    rw [ha', ENNReal.mul_top hn0] at heq
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top j) hb.ne) heq.symm

private theorem integrable_cycle_iff (μ : PMF ℕ) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (F : (Fin n → ℝ) → ℝ) (hF : ∀ (x : Fin n → ℝ) (i : ℕ), F (cyclicShift i x) = F x) :
    Integrable (fun v => F (realSteps v))
        ((Measure.pi fun _ : Fin n => μ.toMeasure).restrict (countForestCodes j n)) ↔
      Integrable (fun v => F (realSteps v))
        ((Measure.pi fun _ : Fin n => μ.toMeasure).restrict (countForestBridges j n)) := by
  obtain ⟨hp, hn'⟩ := natCast_mul_lintegral_parts μ hj F hF
  have hpf := finite_iff_of_nat_mul_eq n j (by omega) hj _ _ hp
  have hnf := finite_iff_of_nat_mul_eq n j (by omega) hj _ _ hn'
  let G := fun v : Fin n → ℕ => F (realSteps v)
  have hic : Integrable G
      ((Measure.pi fun _ : Fin n => μ.toMeasure).restrict (countForestCodes j n)) ↔
      ((∫⁻ v in countForestCodes j n, ENNReal.ofReal (G v)
          ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) < ∞ ∧
        (∫⁻ v in countForestCodes j n, ENNReal.ofReal (-G v)
          ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) < ∞) := by
    constructor
    · intro h
      have hf := h.2
      rw [hasFiniteIntegral_iff_enorm, lintegral_norm_split, ENNReal.add_lt_top] at hf
      exact hf
    · intro h
      refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm, lintegral_norm_split, ENNReal.add_lt_top]
      exact h
  have hib : Integrable G
      ((Measure.pi fun _ : Fin n => μ.toMeasure).restrict (countForestBridges j n)) ↔
      ((∫⁻ v in countForestBridges j n, ENNReal.ofReal (G v)
          ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) < ∞ ∧
        (∫⁻ v in countForestBridges j n, ENNReal.ofReal (-G v)
          ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) < ∞) := by
    constructor
    · intro h
      have hf := h.2
      rw [hasFiniteIntegral_iff_enorm, lintegral_norm_split, ENNReal.add_lt_top] at hf
      exact hf
    · intro h
      refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm, lintegral_norm_split, ENNReal.add_lt_top]
      exact h
  exact hic.trans ((and_congr hpf hnf).trans hib.symm)

private theorem toReal_natCast_mul_eq {n j : ℕ} {a b : ℝ≥0∞}
    (h : (n : ℝ≥0∞) * a = (j : ℝ≥0∞) * b) :
    (n : ℝ) * a.toReal = (j : ℝ) * b.toReal := by
  rw [← ENNReal.toReal_natCast, ← ENNReal.toReal_mul, h, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]

private theorem integral_cycle_finite (μ : PMF ℕ) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (F : (Fin n → ℝ) → ℝ) (hF : ∀ (x : Fin n → ℝ) (i : ℕ), F (cyclicShift i x) = F x) :
    ∫ v in countForestCodes j n, F (realSteps v) ∂(Measure.pi fun _ : Fin n => μ.toMeasure) =
      (j / n : ℝ) * ∫ v in countForestBridges j n, F (realSteps v)
        ∂(Measure.pi fun _ : Fin n => μ.toMeasure) := by
  by_cases hi : Integrable (fun v => F (realSteps v))
    ((Measure.pi fun _ : Fin n => μ.toMeasure).restrict (countForestCodes j n))
  · have hi' := (integrable_cycle_iff μ hn hj F hF).mp hi
    obtain ⟨hp, hn'⟩ := natCast_mul_lintegral_parts μ hj F hF
    have hpr := toReal_natCast_mul_eq hp
    have hnr := toReal_natCast_mul_eq hn'
    have hscaled :
        (n : ℝ) * ∫ v in countForestCodes j n, F (realSteps v)
          ∂(Measure.pi fun _ : Fin n => μ.toMeasure) =
        (j : ℝ) * ∫ v in countForestBridges j n, F (realSteps v)
          ∂(Measure.pi fun _ : Fin n => μ.toMeasure) := by
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi']
      linarith
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [show (j / n : ℝ) * ∫ v in countForestBridges j n, F (realSteps v)
        ∂(Measure.pi fun _ : Fin n => μ.toMeasure) =
      ((j : ℝ) * ∫ v in countForestBridges j n, F (realSteps v)
        ∂(Measure.pi fun _ : Fin n => μ.toMeasure)) / n by ring]
    exact (eq_div_iff hn0).2 (by simpa [mul_comm] using hscaled)
  · have hi' : ¬ Integrable (fun v => F (realSteps v))
      ((Measure.pi fun _ : Fin n => μ.toMeasure).restrict (countForestBridges j n)) :=
      mt (integrable_cycle_iff μ hn hj F hF).mpr hi
    rw [integral_undef hi, integral_undef hi']
    simp

private theorem integral_stepsLaw_preimage (μ : PMF ℕ) {n : ℕ}
    (C : Set (Fin n → ℕ)) (F : (Fin n → ℝ) → ℝ) :
    ∫ ω in (fun ω (i : Fin n) => ω i) ⁻¹' C,
        F (realSteps (fun i : Fin n => ω i)) ∂stepsLaw μ =
      ∫ v in C, F (realSteps v) ∂(Measure.pi fun _ : Fin n => μ.toMeasure) := by
  let c : (ℕ → ℕ) → (Fin n → ℕ) := fun ω i => ω i
  let G : (Fin n → ℕ) → ℝ := fun v => F (realSteps v)
  have hc : Measurable c := by dsimp [c]; fun_prop
  have hG : StronglyMeasurable G := (measurable_of_countable _).stronglyMeasurable
  change ∫ ω in c ⁻¹' C, G (c ω) ∂stepsLaw μ = ∫ v in C, G v
    ∂(Measure.pi fun _ : Fin n => μ.toMeasure)
  calc
    _ = ∫ v, G v ∂((stepsLaw μ).restrict (c ⁻¹' C)).map c :=
      (integral_map hc.aemeasurable hG.aestronglyMeasurable).symm
    _ = _ := by
      rw [← Measure.restrict_map hc (Set.to_countable C).measurableSet, stepsLaw_map_counts]

private theorem ratio_eq_of_nat_mul_cycle {n j a b c d : ℝ≥0∞}
    (hn : n ≠ 0) (hj : j ≠ 0) (hnt : n ≠ ∞) (hjt : j ≠ ∞)
    (hcycle : n * c = j * d) (hmass : n * a = j * b) : b * c = a * d := by
  have hmul : (n * j) * (b * c) = (n * j) * (a * d) := by
    calc
      (n * j) * (b * c) = (j * b) * (n * c) := by ac_rfl
      _ = (j * b) * (j * d) := by rw [hcycle]
      _ = (n * a) * (j * d) := by rw [hmass]
      _ = (n * j) * (a * d) := by ac_rfl
  calc
    b * c = ((n * j)⁻¹ * (n * j)) * (b * c) := by
      rw [ENNReal.inv_mul_cancel (mul_ne_zero hn hj) (ENNReal.mul_ne_top hnt hjt), one_mul]
    _ = (n * j)⁻¹ * ((n * j) * (b * c)) := by ac_rfl
    _ = (n * j)⁻¹ * ((n * j) * (a * d)) := by rw [hmul]
    _ = a * d := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (mul_ne_zero hn hj)
        (ENNReal.mul_ne_top hnt hjt), one_mul]

private theorem cond_product_cycle_map (μ : PMF ℕ) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (F : (Fin n → ℝ) → ℝ) (hF : ∀ (x : Fin n → ℝ) (i : ℕ), F (cyclicShift i x) = F x) :
    ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countForestCodes j n]).map
        (fun v => F (realSteps v)) =
      ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countForestBridges j n]).map
        (fun v => F (realSteps v)) := by
  let ν := Measure.pi fun _ : Fin n => μ.toMeasure
  let G : (Fin n → ℕ) → ℝ := fun v => F (realSteps v)
  have hG : Measurable G := measurable_of_countable _
  have hinv : ∀ v i, G (rotateCounts i v) = G v := by
    intro v i
    dsimp only [G]
    rw [realSteps_rotateCounts, hF]
  have hscaled (A : Set ℝ) (hA : MeasurableSet A) :
      (n : ℝ≥0∞) * (ν.restrict (countForestCodes j n)) (G ⁻¹' A) =
        (j : ℝ≥0∞) * (ν.restrict (countForestBridges j n)) (G ⁻¹' A) := by
    have h := natCast_mul_lintegral_cycle μ hj
      (fun v => A.indicator (fun _ => (1 : ℝ≥0∞)) (G v)) (by
        intro v i
        rw [hinv])
    simpa only [lintegral_indicator_const_comp hG hA, one_mul] using h
  have hmass : (n : ℝ≥0∞) * ν (countForestCodes j n) =
      (j : ℝ≥0∞) * ν (countForestBridges j n) := by
    have h := natCast_mul_lintegral_cycle μ (n := n) (j := j) hj
      (fun _ => (1 : ℝ≥0∞)) (fun _ _ => rfl)
    simpa only [setLIntegral_one] using h
  by_cases hb : ν (countForestBridges j n) = 0
  · have hc : ν (countForestCodes j n) = 0 := by
      rw [hb, mul_zero] at hmass
      have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact (mul_eq_zero.mp hmass).resolve_left hn0
    change (ν[|countForestCodes j n]).map G = (ν[|countForestBridges j n]).map G
    rw [cond_eq_zero_of_meas_eq_zero hc, cond_eq_zero_of_meas_eq_zero hb]
  · have hc : ν (countForestCodes j n) ≠ 0 := by
      intro hc
      rw [hc, mul_zero] at hmass
      have hj0 : (j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      exact hb ((mul_eq_zero.mp hmass.symm).resolve_left hj0)
    have hbt : ν (countForestBridges j n) ≠ ∞ := measure_ne_top _ _
    have hct : ν (countForestCodes j n) ≠ ∞ := measure_ne_top _ _
    change (ν[|countForestCodes j n]).map G = (ν[|countForestBridges j n]).map G
    ext A hA
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hG.aemeasurable,
      Measure.map_smul _ hG.aemeasurable, Measure.smul_apply, Measure.smul_apply,
      Measure.map_apply hG hA, Measure.map_apply hG hA]
    simp only [smul_eq_mul, ← ENNReal.div_eq_inv_mul]
    apply (ENNReal.div_eq_div_iff hb hbt hc hct).2
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hj0 : (j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    exact ratio_eq_of_nat_mul_cycle hn0 hj0 (ENNReal.natCast_ne_top n)
      (ENNReal.natCast_ne_top j) (hscaled A hA) hmass

private theorem cond_stepsLaw_cycle_map (μ : PMF ℕ) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (F : (Fin n → ℝ) → ℝ) (hF : ∀ (x : Fin n → ℝ) (i : ℕ), F (cyclicShift i x) = F x) :
    ((stepsLaw μ)[|{ω | hittingTime j ω = n}]).map
        (fun ω => F (fun i => (steps n ω i : ℝ))) =
      ((stepsLaw μ)[|{ω | walk ω n = -(j : ℤ)}]).map
        (fun ω => F (fun i => (steps n ω i : ℝ))) := by
  let c : (ℕ → ℕ) → (Fin n → ℕ) := fun ω i => ω i
  let G : (Fin n → ℕ) → ℝ := fun v => F (realSteps v)
  have hc : Measurable c := by dsimp [c]; fun_prop
  have hG : Measurable G := measurable_of_countable _
  have hleft : ((stepsLaw μ)[|{ω | hittingTime j ω = n}]).map (fun ω => G (c ω)) =
      ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countForestCodes j n]).map G := by
    rw [hittingTime_event_eq_preimage]
    change ((stepsLaw μ)[|c ⁻¹' countForestCodes j n]).map (G ∘ c) = _
    rw [← Measure.map_map hG hc, map_cond_preimage _ _ hc _
      (Set.to_countable _).measurableSet, stepsLaw_map_counts]
  have hright : ((stepsLaw μ)[|{ω | walk ω n = -(j : ℤ)}]).map (fun ω => G (c ω)) =
      ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countForestBridges j n]).map G := by
    rw [walk_endpoint_event_eq_preimage]
    change ((stepsLaw μ)[|c ⁻¹' countForestBridges j n]).map (G ∘ c) = _
    rw [← Measure.map_map hG hc, map_cond_preimage _ _ hc _
      (Set.to_countable _).measurableSet, stepsLaw_map_counts]
  change ((stepsLaw μ)[|{ω | hittingTime j ω = n}]).map (fun ω => G (c ω)) =
    ((stepsLaw μ)[|{ω | walk ω n = -(j : ℤ)}]).map (fun ω => G (c ω))
  rw [hleft, hright]
  exact cond_product_cycle_map μ hn hj F hF

private theorem integral_cycle_infinite (μ : PMF ℕ) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (F : (Fin n → ℝ) → ℝ) (hF : ∀ (x : Fin n → ℝ) (i : ℕ), F (cyclicShift i x) = F x) :
    ∫ ω in {ω | hittingTime j ω = n}, F (fun i => (steps n ω i : ℝ)) ∂stepsLaw μ =
      (j / n : ℝ) * ∫ ω in {ω | walk ω n = -(j : ℤ)},
        F (fun i => (steps n ω i : ℝ)) ∂stepsLaw μ := by
  change (∫ ω in {ω | hittingTime j ω = n}, F (realSteps fun i : Fin n => ω i) ∂stepsLaw μ) =
    (j / n : ℝ) * ∫ ω in {ω | walk ω n = -(j : ℤ)},
      F (realSteps fun i : Fin n => ω i) ∂stepsLaw μ
  rw [hittingTime_event_eq_preimage, walk_endpoint_event_eq_preimage,
    integral_stepsLaw_preimage, integral_stepsLaw_preimage]
  exact integral_cycle_finite μ hn hj F hF

end StableBGWTailBounds.Lemma11

namespace StableBGWTailBounds

/-- Lemma 11 (`lem:shifts`): for a function `F` invariant under cyclic shifts,
`E[F(X) 1_{ζ_j = n}] = (j / n) E[F(X) 1_{W_n = -j}]`, and `F(X)` has the same law conditionally
on `ζ_j = n` and on `W_n = -j`. It holds for every offspring law. -/
theorem lemma11_proof (μ : PMF ℕ) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (F : (Fin n → ℝ) → ℝ) (hF : ∀ (x : Fin n → ℝ) (i : ℕ), F (cyclicShift i x) = F x) :
    (∫ ω in {ω | hittingTime j ω = n}, F (fun i => (steps n ω i : ℝ)) ∂stepsLaw μ =
        (j / n : ℝ) * ∫ ω in {ω | walk ω n = -(j : ℤ)},
          F (fun i => (steps n ω i : ℝ)) ∂stepsLaw μ) ∧
      ((stepsLaw μ)[|{ω | hittingTime j ω = n}]).map
          (fun ω => F fun i => (steps n ω i : ℝ)) =
        ((stepsLaw μ)[|{ω | walk ω n = -(j : ℤ)}]).map
          (fun ω => F fun i => (steps n ω i : ℝ)) := by
  exact ⟨Lemma11.integral_cycle_infinite μ hn hj F hF,
    Lemma11.cond_stepsLaw_cycle_map μ hn hj F hF⟩

end StableBGWTailBounds
