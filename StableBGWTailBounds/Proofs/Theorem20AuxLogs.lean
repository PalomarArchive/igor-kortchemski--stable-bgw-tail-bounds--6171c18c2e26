/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Proofs.Theorem20AuxMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic offspring-tail estimates for Theorem 20
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Asymptotics BGW BGW.StableTrees
open BGW.LocallyFinite BGW.Combinatorics.NonCrossingTree
open scoped ENNReal BigOperators Topology

namespace StableBGWTailBounds.Theorem20

variable {c : ℝ}

/-- The upper logarithmic threshold `b_n` in the proof of Theorem 20 (`thm:nc`). -/
noncomputable def upperThreshold (c : ℝ) (n : ℕ) : ℝ :=
  Real.logb 3 n + Real.logb 3 (Real.logb 3 n) + c * Real.logb 3 (Real.logb 3 n)

/-- The lower logarithmic threshold `a_n` in the proof of Theorem 20 (`thm:nc`). -/
noncomputable def lowerThreshold (c : ℝ) (n : ℕ) : ℝ :=
  Real.logb 3 n + Real.logb 3 (Real.logb 3 n) - c * Real.logb 3 (Real.logb 3 n)

/-- The upper threshold, as written in Theorem 20. -/
theorem upperThreshold_def (c : ℝ) (n : ℕ) : upperThreshold c n =
    Real.logb 3 n + Real.logb 3 (Real.logb 3 n) + c * Real.logb 3 (Real.logb 3 n) := by
  rw [upperThreshold]

/-- The lower threshold, as written in Theorem 20. -/
theorem lowerThreshold_def (c : ℝ) (n : ℕ) : lowerThreshold c n =
    Real.logb 3 n + Real.logb 3 (Real.logb 3 n) - c * Real.logb 3 (Real.logb 3 n) := by
  rw [lowerThreshold]

/-- The base-three logarithm tends to infinity on natural indices. -/
theorem tendsto_ncLog :
    Tendsto (fun n : ℕ => Real.logb 3 n) atTop atTop :=
  Real.tendsto_logb_atTop (by norm_num) |>.comp tendsto_natCast_atTop_atTop

/-- The iterated base-three logarithm tends to infinity on natural indices. -/
theorem tendsto_ncLogLog :
    Tendsto (fun n : ℕ => Real.logb 3 (Real.logb 3 n)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_ncLog

/-- The iterated logarithm is little-o of the logarithm. -/
theorem tendsto_loglog_div_log :
    Tendsto (fun n : ℕ => Real.logb 3 (Real.logb 3 n) / Real.logb 3 n) atTop (𝓝 0) := by
  exact Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero.comp tendsto_ncLog

/-- The lower threshold is eventually at least one. -/
theorem eventually_lowerThreshold_ge_one :
    ∀ᶠ n : ℕ in atTop, 1 ≤ lowerThreshold c n := by
  have hlim : Tendsto (fun n : ℕ => (c - 1) *
      (Real.logb 3 (Real.logb 3 n) / Real.logb 3 n)) atTop (𝓝 0) := by
    simpa using tendsto_loglog_div_log.const_mul (c - 1)
  filter_upwards [tendsto_ncLog.eventually_ge_atTop 2,
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn hnll
  dsimp [lowerThreshold]
  have hlp : 0 < Real.logb 3 n := by linarith
  have hh0 : (c - 1) * Real.logb 3 (Real.logb 3 n) / Real.logb 3 n < 1 / 2 := by
    convert hnll using 1; ring
  have hh := (div_lt_iff₀ hlp).mp hh0
  nlinarith

/-- Expanded form of the upper logarithmic threshold. -/
theorem upperThreshold_eq (c : ℝ) (n : ℕ) : upperThreshold c n =
    Real.logb 3 n + (1 + c) * Real.logb 3 (Real.logb 3 n) := by
  dsimp [upperThreshold]
  ring

private theorem rpow_threshold (x y : ℝ) (hx : 0 < x) :
    (3 : ℝ) ^ (x + y * Real.logb 3 x) = (3 : ℝ) ^ x * x ^ y := by
  rw [Real.rpow_add (by positivity), mul_comm y (Real.logb 3 x),
    Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3),
    Real.rpow_logb (by norm_num) (by norm_num) hx]

/-- The shifted upper rounded offspring tail, used for both rooted and graph maximum degrees. -/
theorem eventually_shifted_upper_tail (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      n * uniformTreeOrdinaryOffspring.toMeasure.real
          (Set.Ici ⌈upperThreshold c n - 1⌉₊) ≤ C / Real.logb 3 n ^ c := by
  have hsmall := tendsto_loglog_div_log.eventually
    (gt_mem_nhds (show 0 < 1 / (1 + c) by positivity))
  have hbign : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.logb 3 n :=
    tendsto_ncLog.eventually_ge_atTop 2
  have hbigll : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.logb 3 (Real.logb 3 n) :=
    tendsto_ncLogLog.eventually_ge_atTop 0
  refine ⟨9, by norm_num, ?_⟩
  filter_upwards [hsmall, hbign, hbigll] with n hn hnL hnLL
  have hL : 1 < Real.logb 3 n := by linarith
  have hn0 : n ≠ 0 := by
    intro hzero
    subst n
    norm_num at hnL
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hcoef : (1 + c) * Real.logb 3 (Real.logb 3 n) ≤ Real.logb 3 n := by
    apply le_of_lt
    have hsmall' := (div_lt_iff₀ (by linarith : 0 < Real.logb 3 n)).mp hn
    calc
      (1 + c) * Real.logb 3 (Real.logb 3 n) <
          (1 + c) * (1 / (1 + c) * Real.logb 3 n) := mul_lt_mul_of_pos_left hsmall' (by positivity)
      _ = Real.logb 3 n := by field_simp
  let b := upperThreshold c n - 1
  let k := ⌈b⌉₊
  have hb : b = Real.logb 3 n - 1 + (1 + c) * Real.logb 3 (Real.logb 3 n) := by
    dsimp [b, upperThreshold]
    ring
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hbL : b + 1 ≤ 3 * Real.logb 3 n := by rw [hb]; linarith
  have hbk : b ≤ (k : ℝ) := by exact_mod_cast Nat.le_ceil b
  have hkb : (k : ℝ) < b + 1 := Nat.ceil_lt_add_one hb0
  have hpow : (3 : ℝ) ^ b ≤ (3 : ℝ) ^ k := by
    rw [← Real.rpow_natCast (3 : ℝ) k]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hbk
  have hthree : (3 : ℝ) ^ b = (n : ℝ) / 3 * Real.logb 3 n ^ (1 + c) := by
    rw [hb, show Real.logb 3 n - 1 + (1 + c) * Real.logb 3 (Real.logb 3 n) =
      Real.logb 3 n + (1 + c) * Real.logb 3 (Real.logb 3 n) - 1 by ring,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 3),
      rpow_threshold (Real.logb 3 n) (1 + c) (by positivity),
      Real.rpow_logb (by norm_num) (by norm_num) hnpos, Real.rpow_one]
    ring
  have hmain : (n : ℝ) * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k) ≤
      (3 + 2 * (b + 1)) / Real.logb 3 n ^ (1 + c) := by
    rw [ordinary_tail_formula, pow_succ, ← mul_div_assoc]
    have hnum : (3 : ℝ) + 2 * k ≤ 3 + 2 * (b + 1) := by linarith
    calc
      (n : ℝ) * (3 + 2 * k : ℝ) / (3 ^ k * 3) ≤
          n * (3 + 2 * (b + 1)) / (3 ^ k * 3) := by gcongr
      _ ≤ n * (3 + 2 * (b + 1)) / ((3 : ℝ) ^ b * 3) := by gcongr
      _ = _ := by rw [hthree]; field_simp
  refine hmain.trans ?_
  have hnum : 3 + 2 * (b + 1) ≤ 9 * Real.logb 3 n := by linarith
  calc
    _ ≤ (9 * Real.logb 3 n) / Real.logb 3 n ^ (1 + c) := by gcongr
    _ = _ := by
      rw [Real.rpow_add (by linarith : 0 < Real.logb 3 n), Real.rpow_one]
      field_simp

/-- At the lower threshold, `n` times the offspring tail is at least of order `(log_3 n)^c`, as used
for the second bound of Theorem 20 (`thm:nc`). -/
theorem eventually_lower_tail (_hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      C * Real.logb 3 n ^ c ≤
        n * uniformTreeOrdinaryOffspring.toMeasure.real
          (Set.Ici (⌊lowerThreshold c n⌋₊ + 1)) := by
  have hlim : Tendsto (fun n : ℕ => (1 - c) *
      (Real.logb 3 (Real.logb 3 n) / Real.logb 3 n)) atTop (𝓝 0) := by
    simpa using tendsto_loglog_div_log.const_mul (1 - c)
  have hsmall := hlim.eventually
    (Ioo_mem_nhds (a := (-(1 / 2) : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hbign : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.logb 3 n :=
    tendsto_ncLog.eventually_ge_atTop 2
  refine ⟨1 / 9, by norm_num, ?_⟩
  filter_upwards [hsmall, hbign] with n hn hnL
  have hL : 0 < Real.logb 3 n := by linarith
  have hn0 : n ≠ 0 := by
    intro hzero
    subst n
    norm_num at hnL
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  let a := lowerThreshold c n
  let k := ⌊a⌋₊ + 1
  have ha : a = Real.logb 3 n + (1 - c) * Real.logb 3 (Real.logb 3 n) := by
    dsimp [a, lowerThreshold]
    ring
  have hsmall' : (-(1 / 2) : ℝ) < (1 - c) *
      (Real.logb 3 (Real.logb 3 n) / Real.logb 3 n) ∧
      (1 - c) * (Real.logb 3 (Real.logb 3 n) / Real.logb 3 n) < 1 / 2 := hn
  have hlow : (-(1 / 2) : ℝ) <
      ((1 - c) * Real.logb 3 (Real.logb 3 n)) / Real.logb 3 n := by
    convert hsmall'.1 using 1 ; ring
  have hhigh : ((1 - c) * Real.logb 3 (Real.logb 3 n)) / Real.logb 3 n <
      (1 / 2 : ℝ) := by
    convert hsmall'.2 using 1 ; ring
  have hcoeflo := (lt_div_iff₀ hL).mp hlow
  have hcoefhi := (div_lt_iff₀ hL).mp hhigh
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have haL : Real.logb 3 n / 2 < a := by rw [ha]; linarith
  have haL' : a < 2 * Real.logb 3 n := by rw [ha]; linarith
  have hak : a < (k : ℝ) := by exact_mod_cast Nat.lt_floor_add_one a
  have hka : (k : ℝ) ≤ a + 1 := by
    dsimp [k]
    push_cast
    linarith [Nat.floor_le ha0]
  have hpow : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (a + 1) := by
    rw [← Real.rpow_natCast (3 : ℝ) k]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hka
  have hthree : (3 : ℝ) ^ a = (n : ℝ) * Real.logb 3 n ^ (1 - c) := by
    rw [ha, rpow_threshold _ _ hL, Real.rpow_logb (by norm_num) (by norm_num) hnpos]
  have htwo : Real.logb 3 n ≤ 3 + 2 * a := by linarith
  have hnum : (3 : ℝ) + 2 * a ≤ 3 + 2 * k := by linarith
  change _ ≤ n * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k)
  rw [ordinary_tail_formula, pow_succ, ← mul_div_assoc]
  calc
    (1 / 9 : ℝ) * Real.logb 3 n ^ c =
        Real.logb 3 n / (9 * Real.logb 3 n ^ (1 - c)) := by
      rw [Real.rpow_sub hL, Real.rpow_one]
      field_simp
    _ ≤ (3 + 2 * a) / (9 * Real.logb 3 n ^ (1 - c)) := by
      gcongr
    _ = (n : ℝ) * (3 + 2 * a) / (3 * (3 : ℝ) ^ a * 3) := by
      rw [hthree]
      field_simp
      ring
    _ ≤ n * (3 + 2 * a) / (3 ^ k * 3) := by
      have hpow' := Real.rpow_add (show 0 < (3 : ℝ) by norm_num) a 1
      rw [Real.rpow_one] at hpow'
      rw [hpow'] at hpow
      gcongr
      simpa only [mul_comm] using hpow
    _ ≤ n * (3 + 2 * k) / (3 ^ k * 3) := by
      gcongr
    _ = n * (3 + 2 * k) / (3 ^ k * 3) := rfl

/-- The upper threshold is eventually below `√n`. -/
theorem eventually_upperThreshold_le_sqrt :
    ∀ᶠ n : ℕ in atTop, upperThreshold c n + 1 ≤ Real.sqrt n := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv := (Real.isLittleO_logb_id_atTop (b := 3)).tendsto_div_nhds_zero.comp hsqrt
  have hsmall := hdiv.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  have hsmallcoef : Tendsto (fun n : ℕ => (1 + c) *
      (Real.logb 3 (Real.logb 3 n) / Real.logb 3 n)) atTop (𝓝 0) := by
    simpa using tendsto_loglog_div_log.const_mul (1 + c)
  have hcoefev := hsmallcoef.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [hsmall, hcoefev, eventually_ge_atTop 2,
    tendsto_ncLogLog.eventually_ge_atTop 0,
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3] with
    n hn hnc hnN hnLL hnsqrt
  change (3 : ℝ) ≤ Real.sqrt n at hnsqrt
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hlog : Real.logb 3 (Real.sqrt n) = Real.logb 3 n / 2 := by
    rw [hs, Real.logb_rpow_eq_mul_logb_of_pos hnpos]
    ring
  change Real.logb 3 (Real.sqrt n) / Real.sqrt n < 1 / 4 at hn
  rw [hlog] at hn
  have hspos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hn1 : (1 : ℕ) < n := by omega
  have hL : 0 < Real.logb 3 n := by
    exact Real.logb_pos (by norm_num) (by exact_mod_cast hn1)
  have hLsmall : Real.logb 3 n ≤ Real.sqrt n / 2 := by
    have hh := (div_lt_iff₀ hspos).mp hn
    nlinarith
  have hcoef : (1 + c) * Real.logb 3 (Real.logb 3 n) ≤
      Real.logb 3 n / 4 := by
    have hh0 : (1 + c) * Real.logb 3 (Real.logb 3 n) / Real.logb 3 n < 1 / 4 := by
      convert hnc using 1; ring
    have hh := (div_lt_iff₀ hL).mp hh0
    convert hh.le using 1; ring
  rw [show upperThreshold c n = Real.logb 3 n +
    (1 + c) * Real.logb 3 (Real.logb 3 n) by dsimp [upperThreshold]; ring]
  linarith

private theorem eventually_log_rpow_le_sqrt {c : ℝ} (_hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.logb 3 n ^ c ≤ Real.sqrt n * Real.log 3 / 2 := by
  have h0 := (isLittleO_log_rpow_rpow_atTop c (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hevent := h0.eventually (gt_mem_nhds (show 0 < (Real.log 3) ^ (c + 1) / 2 by positivity))
  filter_upwards [hevent, Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually_ge_atTop 0,
    eventually_ge_atTop 1] with n hn hnlog hnN
  have hnp : (0 : ℝ) < n := by exact_mod_cast hnN
  have hs : Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hlogpow : ((Real.log n / Real.log 3) ^ c) =
      Real.log n ^ c / Real.log 3 ^ c := Real.div_rpow hnlog (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)) c
  rw [Real.logb]
  rw [hlogpow]
  change Real.log n ^ c / (n : ℝ) ^ (1 / 2 : ℝ) < Real.log 3 ^ (c + 1) / 2 at hn
  have hsp : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hnp _
  rw [div_lt_iff₀ hsp] at hn
  rw [Real.rpow_add (Real.log_pos (by norm_num : (1 : ℝ) < 3)), Real.rpow_one] at hn
  have hpos : 0 < Real.log 3 ^ c := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
  have hsqrt : 0 < Real.sqrt n := by rw [hs]; exact hsp
  apply (div_le_iff₀ hpos).mpr
  apply le_of_lt
  calc
    Real.log n ^ c < Real.log 3 ^ c * Real.log 3 / 2 * (n : ℝ) ^ (1 / 2 : ℝ) := hn
    _ = Real.sqrt n * Real.log 3 / 2 * Real.log 3 ^ c := by rw [hs]; ring

/-- The square-root offspring tail is negligible against the lower exponential error. -/
theorem eventually_cutoff_tail {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      n * uniformTreeOrdinaryOffspring.toMeasure.real
          (Set.Ici (⌊Real.sqrt n⌋₊ + 1)) * Real.exp (Real.logb 3 n ^ c) ≤ C := by
  have hx : Tendsto (fun n : ℕ => Real.sqrt n * Real.log 3) atTop atTop := by
    simpa only [mul_comm, Function.comp_def] using
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (Real.log_pos (by norm_num : (1 : ℝ) < 3))
  have hK : 0 < 7 / (3 * Real.log 3 ^ (3 : ℝ)) := by positivity
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (1 / 2 : ℝ)
    (by positivity)).comp hx).const_mul (7 / (3 * Real.log 3 ^ (3 : ℝ)))
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (7 / (3 * Real.log 3 ^ (3 : ℝ))) *
        ((Real.sqrt n * Real.log 3) ^ (3 : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * (Real.sqrt n * Real.log 3))) < 1 := by
    have hlim' : Tendsto (fun n : ℕ =>
        (7 / (3 * Real.log 3 ^ (3 : ℝ))) *
          ((Real.sqrt n * Real.log 3) ^ (3 : ℝ) *
            Real.exp (-(1 / 2 : ℝ) * (Real.sqrt n * Real.log 3)))) atTop (𝓝 0) := by
      simpa using hlim
    apply hlim'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hsqrt : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.sqrt n :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hlog := eventually_log_rpow_le_sqrt hc
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [hsmall, hsqrt, hlog] with n hn hns hnlog
  have hns0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hn0 : n ≠ 0 := by
    intro hz
    subst n
    norm_num at hns
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hlpos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let p := ⌊Real.sqrt n⌋₊ + 1
  let x := Real.sqrt n * Real.log 3
  have hsp : Real.sqrt n < (p : ℝ) := by exact_mod_cast Nat.lt_floor_add_one _
  have hps : (p : ℝ) ≤ Real.sqrt n + 1 := by
    have := Nat.floor_le hns0
    dsimp [p]
    push_cast
    linarith
  have hnum : (3 : ℝ) + 2 * p ≤ 7 * Real.sqrt n := by linarith
  have hpow : Real.exp x ≤ (3 : ℝ) ^ p := by
    have hb : Real.sqrt n ≤ (p : ℝ) := le_of_lt hsp
    rw [show Real.exp x = (3 : ℝ) ^ Real.sqrt n by
      dsimp [x]; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]; congr 1; ring]
    rw [← Real.rpow_natCast (3 : ℝ) p]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
  have hlogb : Real.logb 3 n ^ c ≤ x / 2 := by exact hnlog
  have hexp : Real.exp (Real.logb 3 n ^ c) ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr hlogb
  change (n : ℝ) * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici p) *
    Real.exp (Real.logb 3 n ^ c) ≤ 1
  rw [ordinary_tail_formula, pow_succ]
  have htail : ((3 + 2 * p : ℝ) / (3 ^ p * 3)) ≤
      (7 * Real.sqrt n) / (Real.exp x * 3) := by
    apply (div_le_div_of_nonneg_right hnum (by positivity)).trans
    gcongr
  apply le_of_lt
  calc
    (n : ℝ) * ((3 + 2 * p : ℝ) / (3 ^ p * 3)) * Real.exp (Real.logb 3 n ^ c) ≤
        n * ((7 * Real.sqrt n) / (Real.exp x * 3)) * Real.exp (Real.logb 3 n ^ c) := by
      gcongr
    _ ≤ n * ((7 * Real.sqrt n) / (Real.exp x * 3)) * Real.exp (x / 2) := by
      gcongr
    _ = (7 / (3 * Real.log 3 ^ (3 : ℝ))) *
        (x ^ (3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x)) := by
      rw [show Real.exp (-(1 / 2 : ℝ) * x) = (Real.exp (x / 2))⁻¹ by
        rw [← Real.exp_neg]
        congr 1
        ring]
      have hn_sq : (Real.sqrt n) ^ (2 : ℕ) = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hcube (z : ℝ) : z ^ (3 : ℝ) = z ^ 3 := Real.rpow_natCast z 3
      have hxpow : x ^ (3 : ℝ) = (n : ℝ) * Real.sqrt n * Real.log 3 ^ (3 : ℝ) := by
        simp only [hcube]
        have hn_sq : (Real.sqrt n) ^ (2 : ℕ) = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have hs3 : (Real.sqrt n) ^ 3 = (n : ℝ) * Real.sqrt n := by
          nlinarith [hn_sq]
        dsimp [x]
        calc
          (Real.sqrt n * Real.log 3) ^ 3 = (Real.sqrt n) ^ 3 * Real.log 3 ^ 3 := by ring
          _ = (n : ℝ) * Real.sqrt n * Real.log 3 ^ 3 := by rw [hs3]
      rw [hxpow]
      field_simp
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    _ < 1 := by
      have hs := hn
      change (7 / (3 * Real.log 3 ^ (3 : ℝ))) *
        (x ^ 3 * Real.exp (-(1 / 2 : ℝ) * x)) < 1 at hs
      exact hs

end StableBGWTailBounds.Theorem20
